# Peer probe worker review

Run from this branch with the libraries built.

```
lake env lean notes/axiom-review/probe-worker/ProbeCheck.lean
lake env lean notes/axiom-review/probe-worker/RegistryBoot.lean
GOTOOLCHAIN=go1.27.3 go test -race -count 20 notes/axiom-review/probe-worker/probe_test.go
```

The conditional theorem in ProbeCheck.lean composes the two generated
goroutines with registration. Its conclusion is the existing
`rafthttp.addPeerToProber.spec`. Lean reports the three standard axioms
and `http.RespCloseAny_implOk`. There are three explicit hypotheses to
discharge before this proof can replace the axiom in the linked server.

* `literalGET` must allow the literal probe path and return the original
  Background context. Existing NewRequest admits only two other literal
  paths, and a request produced by WithContext also satisfies reqOwn.
* `namesGET` needs a response or a transport error from the peer's concrete
  transport. The URL proof supplies a plain host, a fixed path, no headers,
  an empty body and the names-only request predicate. It supplies no
  registration evidence for the host. The worker uses the status text
  for diagnostics. Only a 200 reply needs fresh reader permission.
* `decodeProbe.spec` consumes that permission through a fresh decoder.
  The current stream model fetches the global codec before the first
  read. The etcd deployment leaves the registry unset. The constructor
  proof works independently of registration, and the proof for a
  registered codec cannot be applied here. A working scanner also
  needs bounds on buffer growth, the reader's behavior after EOF and
  a decoder for Health including its time field.

## Establishing an empty registry

`RegistryBoot.lean` checks the first call to the actual JSON initializer.
The lock owns half of the registry cell. A server that will never register a
codec can make the other half permanently read-only at nil. Each worker can
then prove that the value read while holding the lock is nil and give the
lock its half back. A process that registers a codec needs the writable
half for `SetCodec` and must keep its existing initialization proof.

This proves the local ownership step. The caller still has to establish
that the package has yet to initialize, then pass the persistent fact from
that point to the probe worker. The proposed scanner change in #102 and
its unregistered branch proof are separate from this initialization step.

## Why close alone on a failed probe

With Go 1.27.3 and a standard HTTP/1 transport, the local test gets
`*http.readWriteCloserBody` on 101 with an Upgrade header, even though
the request was a plain GET. A 200 and a 503 with no data both returned
`http.noBody`. All 60 cases passed under the race detector. The existing
registered-address rule excludes an Upgrade response. A plain URL alone
cannot justify applying that rule. On a non-200 response the worker only
closes the body and records failure. The contract asks for exactly one
Close on that branch.

Registration and Status take the map lock separately. A duplicate
registration leaves the existing target in place. Removal in between can
produce a lookup miss or a different target. Once selected, the monitor
keeps the selected status's own measurement mutex and stop-channel
observation, without owning the right to close the channel.
