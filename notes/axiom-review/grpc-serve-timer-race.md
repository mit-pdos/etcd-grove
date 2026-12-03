# `grpc.Server.Serve.wp_proof` false of the translated model: the deadline timer's race (F1)

Found 2026-12-03 by design study S3.2 (helper s6 of the grpc track lead, session zeldovich-proving-3,
#81; `/shared/tmp/zeldovich-proving-3/grpc/s6/S32-DESIGN.md` §1 F1, §4.1 E1), shown and fixed the same day
(helper m1, branch `grpc-mfix/2026-12-03`; approved by coordinator-E, #81 7370745960). A defect of **our
model** (`models/grpc`), not of etcd or grpc-go. Ledger: `notes/specs-only/ledger.md`, same date.

## The axiom

`Proof/google_golang_org/grpc/Server__Serve.lean`: `axiom grpc.Server.Serve.wp_proof :
grpc.Server.Serve.spec`, the triple `{{ grpcServeTok gs lis a Svc }} gs.Serve(lis) {{ err, RET #err; True }}`
over the translated model's `Serve` (`Serve` → `handleRawConn` → `serveStreams` → `HandleStreams` →
`operateHeaders`, ...). As every WP, it claims that no thread the call forks is ever stuck.

## The defect

The model's `operateHeaders` (`models/grpc/model_transport.go`, before the fix) dispatched a stream with
a `grpc-timeout` like this:

```go
	t.stream = s
	t.mu.Unlock()
	if timeoutSet {
		timer := time.AfterFunc(timeout, func() {
			s.closeStream(contextErr(context.DeadlineExceeded))   // loads s.cancel
			t.write(appendReset(nil, errCodeCancel))
		})
		cancel := s.cancel
		s.cancel = func() { cancel(); timer.Stop() }            // stores s.cancel
	}
```

The timer's callback runs on a goroutine of its own and may fire at once (Perennial's timers fire whenever
the arbitrary clock reaches `when`); `Close` (from `Stop`) reaches `s` through `t.stream`, published before
the store. Both load `s.cancel` (`closeStream`) with nothing ordering them after `operateHeaders`' store: a
data race. In GooseLang a load concurrent with a non-atomic store is stuck, so the post's "no thread stuck"
is false of the translated model for any client that sends `grpc-timeout` (etcd's clients do, for every
call with a deadline). grpc-go v1.84.0 has no race: it arms the timer under `t.mu` and its callback waits
on `cancelUpdated`, closed after the store (`internal/transport/http2_server.go:602-617`).

Evidence: `models/grpc/model_deadline_race_test.go` (`cd models/grpc && GOWORK=off go test -race -run
TestDeadlineTimerRace .`) on the old model: `WARNING: DATA RACE`, read at `closeStream`
(`model_transport.go:1196`, the timer's goroutine), previous write at `operateHeaders` (`:1120`); on the
fixed model it passes (and `internal/grpcdifftest`, `run.sh`, passes, its model mode also under `-race`).

## The fix

The model is grpc-go's again: the timer armed before `t.stream = s; t.mu.Unlock()`, with `cancelUpdated`
(a `MODEL:` note). With it, F2 of the same study: `serverTransport.write` closes the connection under
`wmu` after a failed write, so that no other writer writes after a failed, possibly partial, frame
(grpc-go's `bufWriter` keeps its first error), and the proved net laws for it, `endClosedLb`,
`close_closed_au`, `write_acc_closed` (`GooseLang/Ext/Net/Proto.lean`: a `Write` at a closed end needs no
protocol fact). The axiom's text is unchanged: it is now (as far as this defect goes) a claim about a model
without the race, which S3.2's proof of `Serve` will discharge.

## The results that rested on the false axiom

Every exported result whose axioms include `grpc.Server.Serve.wp_proof`: 31 of 1427, read off
`.lake/tcb.json` of a full build of `grpc-mfix/2026-12-03` (`TCB_CACHE=` empty; the exported roots as
`etc/tcb-report.py` computes them). The same as before the fix: the axiom's text and its users did not
change. Each was, until the fix, conditional on a false axiom for any client sending `grpc-timeout`
(grpc's client sends one for every call whose context has a deadline); collections listing the axiom: `grpc`, `grpcdriver`,
`quepaxa`, `k8s-all-single-process`.

- `authkv_Main` (`Proof.github_com.mit_pdos.etcd_grove.examples.etcd.auth.Results`)
- `auth3_Main` (`Proof.github_com.mit_pdos.etcd_grove.examples.etcd.auth3.Results`)
- `authN_Main` (`Proof.github_com.mit_pdos.etcd_grove.examples.etcd.authN.Results`)
- `authlease_Main` (`Proof.github_com.mit_pdos.etcd_grove.examples.etcd.authlease.Results`)
- `cachekv_Main` (`Proof.github_com.mit_pdos.etcd_grove.examples.etcd.cache.Results`)
- `putgetc_Main` (`Proof.github_com.mit_pdos.etcd_grove.examples.etcd.compacted.Results`)
- `compactkv_Main` (`Proof.github_com.mit_pdos.etcd_grove.examples.etcd.compactwatch.Results`)
- `leasekv_Main` (`Proof.github_com.mit_pdos.etcd_grove.examples.etcd.lease.Results`)
- `leaseN_Main` (`Proof.github_com.mit_pdos.etcd_grove.examples.etcd.leaseN.Results`)
- `leasecatchup_Main` (`Proof.github_com.mit_pdos.etcd_grove.examples.etcd.leasecatchup.Results`)
- `leaseexpiry_Main` (`Proof.github_com.mit_pdos.etcd_grove.examples.etcd.leaseexpiry.Results`)
- `leasegrant_Main` (`Proof.github_com.mit_pdos.etcd_grove.examples.etcd.leasegrant.Results`)
- `linkv3p_Main` (`Proof.github_com.mit_pdos.etcd_grove.examples.etcd.partition.Results`)
- `linkv3p_MainWatch` (`Proof.github_com.mit_pdos.etcd_grove.examples.etcd.partition.Results`)
- `putget_Main` (`Proof.github_com.mit_pdos.etcd_grove.examples.etcd.putget.Results`)
- `putget3_Main` (`Proof.github_com.mit_pdos.etcd_grove.examples.etcd.putget3.Results`)
- `putgetN_Main` (`Proof.github_com.mit_pdos.etcd_grove.examples.etcd.putgetN.Results`)
- `linkvtxn_Main` (`Proof.github_com.mit_pdos.etcd_grove.examples.etcd.txnlin.Results`)
- `txnlinfaultsN_Main` (`Proof.github_com.mit_pdos.etcd_grove.examples.etcd.txnlinfaultsN.Results`)
- `watchkv_Main` (`Proof.github_com.mit_pdos.etcd_grove.examples.etcd.watch.Results`)
- `k8s_all_Main` (`Proof.github_com.mit_pdos.etcd_grove.examples.k8s.all.Results`)
- `k8s_all_MainChecked` (`Proof.github_com.mit_pdos.etcd_grove.examples.k8s.all.Results`)
- `k8s_safe_single_process` (`Proof.github_com.mit_pdos.etcd_grove.examples.k8s.all.Results`)
- `k8s_robust_single_process` (`Proof.github_com.mit_pdos.etcd_grove.examples.k8s.all.TopLevelRobustness`)
- `k8s_compactor_Main` (`Proof.github_com.mit_pdos.etcd_grove.examples.k8s.compactor.Results`)
- `k8s_compactor_MainPartition` (`Proof.github_com.mit_pdos.etcd_grove.examples.k8s.compactor.Results`)
- `k8setcd3_Main` (`Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Results`)
- `k8setcd3_MainCluster` (`Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Results`)
- `k8setcd3_MainPartition` (`Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Results`)
- `github_com.mit_pdos.etcd_grove.examples.lib.grpcdriver.grpcdriver_robust` (`Proof.github_com.mit_pdos.etcd_grove.examples.lib.grpcdriver.TopLevelRobustness`)
- `raxos.examples.quepaxanet.quepaxa_robust` (`QuePaxa.Proof.raxos.examples.quepaxanet.TopLevelRobustness`)
