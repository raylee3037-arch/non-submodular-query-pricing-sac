"""AC3 的有理数复算器。符号由精确分数判定，显示区间向外舍入。
使用相同的 SAC 前提和试验条件，公式出处见 涨幅.md。
"""
import argparse
import sys
from decimal import Context, ROUND_CEILING, ROUND_FLOOR
from fractions import Fraction as F

QUARTER = F(1, 4)
CENTER = F(5, 4)
W5 = F(1, 2**40)


def number(text):
    if text.startswith("2^-") and text[3:].isdigit():
        power = int(text[3:])
        if not 0 <= power <= 4096:
            raise ValueError("二次幂的指数超出可复算范围")
        return F(1, 2**power)
    return F(text)


def show(x, up=False, digits=12):
    if x == 0:
        return "0"
    ctx = Context(prec=digits, rounding=ROUND_CEILING if up else ROUND_FLOOR)
    return str(ctx.divide(x.numerator, x.denominator))


def interval(pair, digits=12):
    a, b = pair
    assert 0 <= a <= b
    if a == b == 0:
        return "0"
    return f"[{show(a, digits=digits)}, {show(b, True, digits)}]"


def threshold(s):
    if not 0 < s <= F(1, 16):
        raise ValueError("需要 0 < s ≤ 1/16")
    e = s*s
    return CENTER+(16-12*e)*e/((1-6*e)*(1+2*e))


def single(s):
    """单门涨幅 z/K 的保守区间，数学上两端都严格。"""
    if not 0 < s <= F(1, 16):
        raise ValueError("需要 0 < s ≤ 1/16")
    return F(1, 2)-4*s*s, F(1, 2)-s*s/5


def query_height(s):
    a, v = F(1, 2)-s*s, QUARTER-F(3, 2)*s*s
    return (3-3*(1-a)*v)/(a*v)


def ref_rate(centers, w, m, x, y):
    """GateBounds.unit_bound。返回 refUnit/log(2) 的保守下界。"""
    a, b, c, d, e, f = (p+side*w for p in centers for side in (-1, 1))
    assert a < b < c < d < e < f
    amp = max((f-c)*(e-a)/((e-d)*(f-a)), (d-a)*(f-b)/((c-b)*(f-a)))
    log_lower = F("0.6931471803")
    assert 1 <= amp < 1+log_lower

    def mass_upper(t):
        return (1+t*t)*(1+t*t/2)

    return (1-(amp-1)/log_lower)/(m*mass_upper(x)+(1-m)*mass_upper(y))


def direct(s, h):
    """AC3Interval.costPlan 及 room 的全部九项检查。"""
    e, w = s*s, s**3
    go = F(1, 2)-e, F(1, 2)+e
    back = QUARTER-F(3, 2)*e, QUARTER+F(3, 2)*e

    def low(g, a, b):
        return min(b+u*(a-b) for u in g)

    def high(g, a, b):
        return max(b+u*(a-b) for u in g)

    def need(g, b, t):
        return max(b+(t-b)/u for u in g)

    p = low(go, low(back, 3, 0), h)
    z = (QUARTER-back[0]*p)/(1-back[0])
    q = low(back, 3, z)
    m3 = need(back, 0, QUARTER)
    m2 = need(go, h, m3)
    m1 = need(back, z, m2)
    k2, k3, k4 = high(back, 3, z), high(go, q, h), high(back, p, 0)
    if not (0 < p and 0 < z < 3 and z < p < m3 and 3 < m1
            and k2 < m2 and k3 < m3 and k4 < QUARTER):
        return None
    f = ref_rate((-s, F(0), s), w, F(1, 2), s+w, s+w)
    r = ref_rate((-4*s/3, -s, F(0)), w, QUARTER, w, 4*s/3+w)
    lo = (m1-3+m3-k3)*f+(m2-k2+QUARTER-k4)*r-((m1-3)+(m2-q)+(m3-p))
    return lo, QUARTER-low(back, p, 0)


def debt(s, h):
    """第二次回送收费 d_s(h)/K，h 可超过 3。"""
    if h < 0:
        raise ValueError("回送要求 h ≥ 0")
    x = threshold(s)-h
    if x <= 0:
        return F(0), F(0)
    e = s*s
    scale = x*min(F(1), x/e)
    lo = scale/2**1373
    hi = min(scale, QUARTER)
    if s <= F(1, 128):
        lo = max(lo, F(245, 10**49)*x*min(x, 10*e, F(1, 10**17))/e)
    # Payments.vertical_upper，只在 h < h_c < 4/3 进入这里。
    v = QUARTER-F(3, 2)*e
    p2 = 3*v
    p = p2+min((h-p2)/2, (h-p2)/(2+2*e))*(1+2*e)
    gap = QUARTER-v*p
    hi = min(hi, max(0, gap-3*QUARTER*p*e, gap/2))
    if h >= 1:
        deficit = v*(1-1/(2+2*e))*x
        hi = min(hi, deficit, 3*deficit**2/e)
    trial = direct(s, h)
    if trial is not None:
        lo, hi = max(lo, trial[0]), min(hi, trial[1])
    assert 0 < lo <= hi
    return lo, hi


def bill(s, h, b):
    """返回直接查询、接桥后再查和涨幅的三组区间。"""
    if not 0 <= h <= b <= 3:
        raise ValueError("两口实验要求 0 ≤ h ≤ b ≤ 3")
    x = threshold(s)-h
    r = query_height(s)-3
    a0, a1 = debt(s, h)
    z0, z1 = debt(s, b)
    if h == b or x <= 0:
        inc = F(0), F(0)
    else:
        ell = min(b-h, x)
        inc = max(a0*ell/x, a0-z1), min(ell*min(F(1), x/(s*s)), a1-z0)
        assert 0 < inc[0] <= inc[1]
    return (r-a1, r-a0), (r-z1, r-z0), inc


def w5_table():
    lines = [
        "# W5 的 33 档第二次回送费",
        "",
        "[临界定理](临界条件.md) · [涨幅与条件](涨幅.md) · [复算器](price_bounds.py)",
        "",
        r"固定 $s=2^{-40}$，$h=i/16$。第一轮全部已供给。这里只给出第二轮 $d_s(h)/K$。",
        "区间端点按 12 位有效数字向外舍入。0 表示数学上恰好为零。表中正价的判定使用精确分数。",
        "",
        "| i | h | 第二次回送 | 费用除以 K |",
        "|---:|---:|---|---:|",
    ]
    for i in range(33):
        h = F(i, 16)
        value = debt(W5, h)
        status = "严格正" if value[0] > 0 else "已供给"
        lines.append(f"| {i} | {h} | {status} | {interval(value)} |")
    return "\n".join(lines)


def main():
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("s", nargs="?", type=number, default=F(1, 128))
    cli.add_argument("h", nargs="?", type=number, default=F(5, 8))
    cli.add_argument("b", nargs="?", type=number, default=F(21, 8))
    mode = cli.add_mutually_exclusive_group()
    mode.add_argument("--single", action="store_true", help="打印单门涨幅范围，只用参数 s")
    mode.add_argument("--w5", action="store_true", help="打印原 W5 的 33 档回送费表")
    args = cli.parse_args()
    if args.w5:
        print(w5_table())
        return
    s, h, b = args.s, args.h, args.b
    try:
        if args.single:
            print(f"单门 s = {s}, z/K ∈", interval(single(s)))
            print("1/2 − z/K ∈", interval((s*s/5, 4*s*s)))
            return
        early, late, delta = bill(s, h, b)
    except ValueError as problem:
        cli.error(str(problem))
    c = threshold(s)
    print(f"s = {s}, h = {h}, b = {b}")
    print(f"h_c = {c}")
    print("h_c − 5/4 ∈", interval((c-CENTER, c-CENTER), 17))
    print("d(h)/K 的区间或精确值为", interval(debt(s, h)))
    print("d(b)/K 的区间或精确值为", interval(debt(s, b)))
    print("直接查 / K ∈", interval(early))
    print("接桥后 / K ∈", interval(late))
    print("严格涨价  Δ/K ∈ "+interval(delta) if delta[0] > 0 else "不涨价  Δ/K = 0")


if __name__ == "__main__":
    main()
