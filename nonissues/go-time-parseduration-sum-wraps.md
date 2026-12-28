---
upstream: known
checked: 2026-12-24
links:
  - golang/go#84128 issue open: this bug
blocks-proof: no
---

# time.ParseDuration: components adding up to 2^64 ns are accepted, as the rest of the sum

`time.ParseDuration("9223372036854775808ns9223372036854775808ns")` returns `0s` and no error, and with `5s` appended it returns
`5s`. The parser adds the components in a `uint64` and checks for overflow after each addition. A sum of exactly 2^63 passes that check (it
is needed for the most negative duration), and adding another 2^63 wraps to 0.

**Why not an issue:** a bug of Go's standard library, not etcd's, already reported there. In etcd it takes a duration flag (such as
`--auto-compaction-retention`) written as two components of 292 years each.

**Reproduction:** `TestParseDurationSumWraps` in
[`nonissues/go-time-parseduration-sum-wraps/parseduration_sum_wraps_test.go`](go-time-parseduration-sum-wraps/parseduration_sum_wraps_test.go),
in any module, go1.27.3:

```
$ go test -run TestParseDurationSumWraps parseduration_sum_wraps_test.go
--- FAIL: TestParseDurationSumWraps (0.00s)
    parseduration_sum_wraps_test.go:12: ParseDuration("9223372036854775808ns9223372036854775808ns") = 0s, nil; want an error
    parseduration_sum_wraps_test.go:12: ParseDuration("-9223372036854775808ns9223372036854775808ns") = 0s, nil; want an error
    parseduration_sum_wraps_test.go:12: ParseDuration("9223372036854775808ns9223372036854775808ns5s") = 5s, nil; want an error
FAIL
FAIL	command-line-arguments	0.005s
FAIL
```

**Cause:** in `ParseDuration` (`src/time/format.go`), `d += v` with `d` and `v` both `1<<63`, and only then `if d > 1<<63`.

## Proof

no: no spec claims that `ParseDuration` rejects every sum out of range. One that said so would be false. etcd's start-up arguments use short
durations, whose sums do not wrap.
