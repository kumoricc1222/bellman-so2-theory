param([ValidateRange(0,19)][int]$StartBatch = 0, [ValidateRange(0,19)][int]$StopBatch = 19)
$ErrorActionPreference = "Stop"
$root = (Resolve-Path (Join-Path $PSScriptRoot "../..")).Path
if ($StartBatch -gt $StopBatch) { throw "Reversed batch range" }
$oldThreads = $env:LEAN_NUM_THREADS
Push-Location $root
try {
    $env:LEAN_NUM_THREADS = "1"
    $logs = Join-Path $root ".lake/rightpilot/arc25_large"
    New-Item -ItemType Directory -Force $logs | Out-Null
    foreach ($batch in $StartBatch..$StopBatch) {
        $i = $batch * 10
        $file = "Bellman/RightPilot/Arc25/SweepData$i.lean"
        $log = Join-Path $logs "batch$i.log"
        $sha = (Get-FileHash -Algorithm SHA256 -LiteralPath $file).Hash
        $timer = [Diagnostics.Stopwatch]::StartNew()
        & lake build "Bellman.RightPilot.Arc25.SweepData$i" *> $log
        $code = $LASTEXITCODE
        $timer.Stop()
        $end = [Math]::Min(198,$i+9)
        "start=$i end=$end exit=$code seconds=$($timer.Elapsed.TotalSeconds) sha256=$sha" |
            Tee-Object -FilePath (Join-Path $logs "receipts.txt") -Append
        if ($code -ne 0) { throw "Build failed at $file. See $log" }
        if ((Get-FileHash -Algorithm SHA256 -LiteralPath $file).Hash -ne $sha) {
            throw "Source changed during the build at $file"
        }
    }
}
finally {
    $env:LEAN_NUM_THREADS = $oldThreads
    Pop-Location
}
