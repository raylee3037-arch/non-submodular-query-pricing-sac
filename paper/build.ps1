param(
    [switch]$Clean
)

$ErrorActionPreference = 'Stop'
if ($env:TEX_BIN -and (Test-Path $env:TEX_BIN)) {
    $env:PATH = "$env:TEX_BIN;$env:PATH"
}

Push-Location $PSScriptRoot
try {
    if ($Clean) {
        Remove-Item -Force -ErrorAction SilentlyContinue main.aux, main.bbl, main.blg, main.log, main.out, main.toc, main.fls, main.fdb_latexmk
    }

    & pdflatex -interaction=nonstopmode -halt-on-error main.tex
    if ($LASTEXITCODE -ne 0) { throw "pdflatex pass 1 failed" }

    & bibtex main
    if ($LASTEXITCODE -ne 0) { throw "bibtex failed" }

    & pdflatex -interaction=nonstopmode -halt-on-error main.tex
    if ($LASTEXITCODE -ne 0) { throw "pdflatex pass 2 failed" }

    & pdflatex -interaction=nonstopmode -halt-on-error main.tex
    if ($LASTEXITCODE -ne 0) { throw "pdflatex pass 3 failed" }

    Write-Output "=== Checking warnings in main.log ==="
    $warnings = Select-String -Path 'main.log' -Pattern 'LaTeX Warning|Package .* Warning|Overfull|Undefined|Missing character'
    if ($warnings) {
        $warnings | ForEach-Object { $_.Line }
    } else {
        Write-Output "ZERO warnings / overfull boxes."
    }
    Write-Output ("Output PDF: " + (Join-Path $PSScriptRoot 'main.pdf'))
} finally {
    Pop-Location
}
