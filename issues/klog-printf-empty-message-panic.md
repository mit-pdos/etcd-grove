---
upstream: none
checked: 2026-12-28
links:
  - kubernetes/klog#283 pr merged: fixed the same panic for `klog.Info("")` and the other `print` functions (2022); the `printf` functions were left as they were
blocks-proof: no
---

# klog: `klog.Errorf("")` panics when the program has set a logger

`klog.Infof`, `Warningf` and `Errorf` panic with "index out of range [-1]" when the formatted message is empty and the
program has called `klog.SetLogger`, or runs with `-skip_headers`. The message need not be a literal `""`:
`klog.Errorf("%s", s)` with an empty `s` does the same.

**Expected:** an empty message is logged as an empty line, as it is without a logger, and as `klog.Error("")` does since
[#283](https://github.com/kubernetes/klog/pull/283).

**Impact:** a program that sets its own logger, which klog's documentation recommends, and formats a message that can be
empty: the goroutine panics, and klog recovers nothing. With klog's default settings the message follows a header, so
there is no panic. Present in v2.140.0 and on `main`.

**Reproduction:** `TestErrorfEmptyMessage` in
[`issues/klog-printf-empty-message-panic/empty_message_test.go`](klog-printf-empty-message-panic/empty_message_test.go),
copied into the root of kubernetes/klog@8edf7b7bd0ce661a7e9283e0d1f52ec358d12469 (2026-11-18), go1.26.0:

```
$ go test . -run TestErrorfEmptyMessage
--- FAIL: TestErrorfEmptyMessage (0.00s)
    empty_message_test.go:16: klog.Errorf("") panicked: runtime error: index out of range [-1]
FAIL
```

**Cause:** with a logger set, `printfDepth` replaces the buffer holding the header by an empty one, formats into it and
reads its last byte, `buf.Bytes()[buf.Len()-1]`, without checking that there is one
([klog.go:781](https://github.com/kubernetes/klog/blob/8edf7b7bd0ce661a7e9283e0d1f52ec358d12469/klog.go#L781)).
`printWithFileLine` has the same line
([klog.go:803](https://github.com/kubernetes/klog/blob/8edf7b7bd0ce661a7e9283e0d1f52ec358d12469/klog.go#L803)); #283 added
the check only in `printWithInfos`
([klog.go:754](https://github.com/kubernetes/klog/blob/8edf7b7bd0ce661a7e9283e0d1f52ec358d12469/klog.go#L754)).

## Proof

no: the verified programs set no logger and pass no `-skip_headers`, which klog's package fact `klogInit` states
(`Proof/k8s_io/apiserver/pkg/storage/etcd3/Base.lean`).

## Fix

Check `buf.Len() == 0` first at both lines, as `printWithInfos` does.
