/-
**`compactkv`** (the client's `kv.Compact`, 2026-11-01): putgetc's file, for putgetc under
compaction pressure (`etcdstart.StartCompactingServer`, revision mode, retention 1; five rounds of a
put of the round's key, a client compaction at the revision before it, a get of the key, and
from the second round a get of the previous round's key at that round's put's revision,
`client.client_Get_kv` with `getAtAu_round`: if `nil`, the previous put's value, by the rounds'
invariant's history; an error skips the check); then (watches across a compaction, W4,
2026-11-01) a watch of the last round's key from revision 2 (`watcher.Watch.spec`), its events
collected (`etcdstart.Collect`, `resp_val`: every event of value `v`, the rounds' `oneValW`), the
member's watch server served with `noDupKeys` (`etcd_watch.wk_served_nd`, `noDupKeys_of_rounds`): a
compaction response is an error, which ends the collection;
putgetc's and putget's history below is the originals'.

Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/compactwatch/Main.lean` (item 9, stage 2,
2026-10-18; over the examples' shared start since 2026-10-22, D33). Lean-first (no Rocq
counterpart).

The steps: `Main`'s premises in the shared start's form (`etcdstart.bootPremise_of`,
`commonPremises`); the ghost state `NewServer` takes (`etcdstart.alloc1`); `etcdstart.StartCompactingServer` (the member's configuration with the auto-compactor on, `NewServer`, `Start`);
`etcdstart.Serve` (`v3rpc.Server`, `Listen`, `go gs.Serve(l)`) with the ghost step
`etcdstart.kv_served` (one gRPC slot; etcd's `Put` and `Range` registered at the address);
`etcdstart.NewClient` (`clientv3.New`); each call's context with the request timeout
(`context.WithTimeout(context.Background(), etcdstart.RequestTimeout)`, `client.wp_WithTimeout_bg`:
an `isContext` whose `Err()` returns client errors, cancelled after the call; since 2026-10-23,
`notes/client-timeouts-plan.md`; `context.Background()` alone, quiet, until then); the client's
invariant at the bootstrap log (`putGetInv_alloc_log`); `cli.Put` (`client_Put_own`, its flag),
`cli.Get` (`client_Get_own`: the first key-value's value is `v`); the check, on the reply's message
(`rangeRespMsg`), takes the `else` branch. Every step's error ends `Main` (`return`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.WatchSrv
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.compactwatch.Main
public import Spec.go_uber_org.zap.NewNop
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.StartCompactingServer
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Serve
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.NewClient
public import Spec.go_etcd_io.etcd.client.v3.WithRev
public import Perennial.Spec.context.Background
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Alloc
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Served
public import Proof.go_etcd_io.etcd.client.v3.ClientPutGet
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.compactwatch.RoundCalls
public import Proof.go_etcd_io.etcd.client.v3.KMClient
public import Proof.go_etcd_io.etcd.client.v3.InvServerKV
public import Proof.go_etcd_io.etcd.client.v3.TimeoutCtx
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.compactwatch.NoDup
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.watch.Served
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Collect
public import Spec.go_etcd_io.etcd.client.v3.watcher__Watch
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.compactwatch.checkCompactRev

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1600000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_compactwatch

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section proof

/-- The rounds' keys, in order (`Main`'s `keys`). -/
abbrev keysL [GooseExts] : List GoString :=
  [go!"k1", go!"k2", go!"k3", go!"k4", go!"k5"]

variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.compactwatch.Assumptions]

/-- **The previous round's key and put's revision** (`Main`'s `prevKey`, `prevRev`): none (`0`), or
a round's key, at most 2 bytes, whose put first fired at a revision at most `pr`, past `0`. -/
def prevOk (γl : GName) (pk : GoString) (pr : w64) : IProp GF :=
  iprop(⌜pr = W64 0⌝ ∨ ∃ (j r0 : Nat), ⌜keysL[j]? = some pk ∧ (r0 : Int) ≤ sint.Z pr ∧
    1 ≤ sint.Z pr ∧ pk.length ≤ 2⌝ ∗ monoListIdxOwn γl j r0)

instance prevOk_persistent (γl : GName) (pk : GoString) (pr : w64) :
    Persistent (prevOk (GF := GF) γl pk pr) := by
  unfold prevOk; infer_instance

set_option maxHeartbeats 800000 in
set_option maxRecDepth 8192 in
theorem Main.wp_proof [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (wp_NewNop : zap.NewNop.spec (GF := GF) (hG := hG))
    (wp_StartCompactingServer : etcdstart.StartCompactingServer.spec (GF := GF) (hG := hG))
    (wp_Serve : etcdstart.Serve.spec (GF := GF) (hG := hG))
    (wp_NewClient : etcdstart.NewClient.spec (GF := GF) (hG := hG))
    (wp_Background : context.Background.spec (GF := GF) (hG := hG))
    (hWT : context.WithTimeoutBackground.spec (GF := GF) (hG := hG))
    (wp_ErrAny : context.ErrAny.spec (GF := GF) (hG := hG))
    (wp_WithRev : WithRev.spec (GF := GF) (hG := hG))
    (wp_Watch : watcher.Watch.spec (GF := GF) (hG := hG))
    (wp_Collect : etcdstart.Collect.spec (GF := GF) (hG := hG))
    (wp_checkCompactRev : checkCompactRev.spec (GF := GF) (hG := hG))
    (hne : mvcc.api.names_nonempty.law) (hP : mvcc.api.persistent.law (GF := GF))
    (hR : mvcc.api.mvccState_reachable.law (GF := GF)) (hRS : mvcc.api.mvccReaders_split.law (GF := GF))
    -- (premises to axioms, 2026-11-24: until then the premise `bootMarshal`) `proto.Marshal`'s spec at a boot conf change
    (wp_MarshalBoot : proto.MarshalBootConfChange.spec (GF := GF) (hG := hG)) :
    Main.spec (GF := GF) (hG := hG) := by
  intro N id ctxs boot Hbf Htb HLv Hrb48 HrbN HwbN Hbuq Hrf Hdbo Hms hAs
  wp_start as ⟨Hstart, Htok, #Hprem⟩
  -- (hub step 7) the client address's listen right, out of the member's start bundle (to `Serve`)
  icases etcdstart.memberStartRes_client _ _ _ rfl $$ Hstart with ⟨Haddr, Hstart⟩
  iunfold premises at Hprem
  iunfold etcdstart.premises at Hprem
  icases Hprem with #Hboot
  -- (premises to axioms, 2026-11-24: until then the premise `bootMarshal`) `proto.Marshal`'s bytes at the
  -- bootstrap log's conf changes, from its trust-boundary spec and the log's bytes (`Hbf.wire`)
  ihave #Hpp : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto $$ []
  · iPkgInit
  ihave #Hmarsh := bootMarshal_of_spec wp_MarshalBoot _ _ _ Hbf.wire $$ Hpp
  -- `Main`'s premises in the shared start's form
  ihave #Hb := etcdstart.bootPremise_of N [id] (LogEntry.toEntries boot 0) ctxs (compactkvDir id)
      go!"compactkv" go!"compactkv"
      (etcdstart.urls1 go!"compactkv" go!"127.0.0.1:23804" go!"127.0.0.1:23794") id cfgOk urlsOk
      (fun _ h => h)
      (fun _ h => h) $$ Hboot
  -- `io.EOF` (the server's and the watch client's)
  ihave #Heof : v3rpc.eofVar (GF := GF) $$ []
  · iapply v3rpc.eofVar_of_init
    iPkgInit
  ihave #Heo : client.eofOk (GF := GF) $$ []
  · iapply (client.eofOk_of_init hAs)
    iPkgInit
  -- `context`'s `closedchan`, from its package's fact
  ihave #Hcci : context.isClosedchanInit (GF := GF) $$ []
  · iapply context.isClosedchanInit_of_init
    iPkgInit
  -- the imports' package facts
  ihave #Pzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Psrv : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
  · iPkgInit
  ihave #Pv3 : isPkgInit (PROP := IProp GF)
      pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc $$ []
  · iPkgInit
  ihave #Pcli : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #Ppb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
  · iPkgInit
  (try wp_auto)
  wp_apply wp_NewNop as %lg #Hlgz
  ihave %Hlg := zapLoggerOk_ne_null lg $$ Hlgz
  (try wp_auto)
  -- the ghost state `NewServer` takes (`alloc1`)
  have hblen0 : boot.length = 1 := by rw [Hbf.boot.1]; rfl
  icases etcdstart.memberStartRes_over _ _ $$ Hstart with ⟨#Hover, Hstart⟩
  imod (etcdstart.alloc1_falseW hne id ctxs boot Hbf (compactkvDir id) (dirOne_member id _)
      (by omega) (by omega) (cret := 1)) $$ Hover Hmarsh
    with ⟨%γ, %ρ, %E₀, %Φs, %γn, #Hpin, %Hal, Hmb, #Hnet, Hetcd⟩
  obtain ⟨hvs, hrule, hboot, hγn1, hγn2, hlog, hkr⟩ := Hal
  -- the rounds' invariant at the bootstrap log
  rw [kvModelSt_boot _ (fun _ _ => True) _ _ (srvBootLogOk_of_BootLog _ _ _ Hbf.boot)]
  imod (roundsInv_alloc ρ.rd (kvModel ρ.rd.kv (bootEntries (LogEntry.toEntries boot 0))) keysL
      go!"v" ⊤ (by
        have h := (kvModel_extends ρ.rd.kv (bootEntries (LogEntry.toEntries boot 0))).length_le
        rw [hlog] at h; simpa using h)
      (by
        rw [etcdstart.kvModel_boot _ _ _ (srvBootLogOk_of_BootLog _ _ _ Hbf.boot), hlog]
        intro cs hcs
        simp [kvStateOf] at hcs
        left; exact hcs)) $$ Hetcd with ⟨%γf, %γl, %γv, #Hinv⟩
  have hblen : (LogEntry.toEntries boot 0).length ≤ 2 ^ 60 := by
    simp [LogEntry.toEntries, hblen0]
  -- `StartCompactingServer("compactkv", "127.0.0.1:23804", clientAddr, retention, lg)`
  -- (2026-10-24, rafthttp stage 6d) the one-member directory is well formed
  have Hdirok : netDirOk (compactkvDir id) :=
    dirOne_ok id _ (by intro h; apply Hbf.idLow; rw [h]; decide) (by decide)
  -- (lease 7(b) Phase B (A)) the peer address reserved for the network's raft protocol (`peerAddrsOk γn`), not
  -- listened on: the start bundle is the fresh bundle at the network `γn`
  imod (etcdstart.memberStartRes_fresh1 _ go!"127.0.0.1:23804" _ γn id (by rw [hγn2]; rfl)) $$ Hstart with Hfresh
  wp_apply (wp_StartCompactingServer N go!"compactkv" go!"127.0.0.1:23804" go!"127.0.0.1:23794"
      (W64 1) lg
      (LogEntry.toEntries boot 0) ctxs (compactkvDir id) id γ ρ E₀ Φs γn .none Htb Hrb48 HrbN HwbN hvs
      hrule hboot hblen hγn1 hγn2 Hdirok
      (by simp [compactkvDir, etcdstart.dir1, dirOne]) (rafthttp.bootCfg_dirOne id _) (by decide) (by decide) (by decide) (by decide) (by decide) (by rw [hkr]; decide) Hbuq Hdbo)
      $$ [Htok Hmb Hfresh]
    as %srv %err Hr
  · iframe; iframe #
  icases Hr with (⟨%Herr, -⟩ | ⟨%Herr, Hup⟩)
  · cases err with
    | nil => exact absurd rfl Herr
    | ok ei => ?_
    wp_auto
    iapply HΦ; itrivial
  subst Herr
  wp_auto
  -- (#92) the member's TLS fallback off, for the flagged start
  ihave ⟨Hup, #Hcca⟩ := etcdstart.memberUp_cca _ _ _ _ _ _ _ $$ Hup
  icases etcdstart.memberUp_served _ _ _ _ _ _ _ $$ Hup with ⟨%E, %cfg, %γw, %HEc, #Hreq, #Hrd, #Hlb,
    #Hsf, Hgo, Hlg3, Hbemu, #Hwb, Hstk, -, -⟩
  obtain ⟨HEa, Hau, ⟨γa, HEm⟩, HElg, HEtr, HEw, HEmto⟩ := HEc
  have HEany : E.authMode ≠ .any := by rw [HEm]; exact nofun
  ihave #HpinM := kvWlIsM_none ρ.kv.au ρ.kv $$ Hpin
  -- `Serve(s, clientAddr)`, with the ghost step `wk_served_nd` (the KV specs and the watch server's
  -- facts at the address; watches across a compaction, W4: the store's fact for watches, no
  -- revision writing a key twice, from the rounds' invariant), the KV methods flagged never refusing (#92)
  haveI := Hms
  ihave #HzlgC : zapLoggerOk cfg.Logger' $$ []
  · rw [HElg]; iexact Hlgz
  wp_apply (wp_Serve srv go!"127.0.0.1:23794" E { ρ with wait := γw } ρ.rd none cfg
      (fun cid mid R => iprop(⌜R.E = E⌝ ∗ etcdKVNRAt go!"127.0.0.1:23794" ∗
        srvGoRes srv ∗
        client.kvRegsAt (⟨go!"127.0.0.1:23794", E, ρ.rd, cid, mid⟩ : client.SrvAt GF) ∗
        watchAddrFacts (EtcdGrove.client.srvWEnv R (etcdstart.srvWOf R.E ρ.rd false) ρ.rd go!"127.0.0.1:23794" [] null null go!"k" null ρ.rd.kv))))
    $$ [Haddr Hlg3 Hbemu Hgo Hstk] as %serr Hs
  · iframe; iframe #
    isplitr
    · ipureintro; exact ⟨HEtr, HEw, Hms, Hbuq, HEany, Htb, HEmto⟩
    iintro %gs %lis %cid %mid %R Hg
    iunfold etcdstart.grpcUpM at Hg
    icases Hg with ⟨%C, %q, %p, %pw, %pa, %il, %im, %iu, %ims, %is, %svcs, %regs, %sregs, %HC,
      #Hgc, Hgsn, #Hq, #Hkvs, -, #Hws, #Hil, #Him, #Hiu, #Hims, #His, -, -, Hgo, Hlis, Hleft, -, #Hics, #Hunr⟩
    obtain ⟨HCA, HCE, Hregs1, -, Hregs2, hRs, hRE, hRw, hRγ, Hnd, HCn⟩ := HC
    -- (#92) the interceptors refusing nothing on their own, at the learner condition
    iunfold etcdstart.srvUnaryNR at Hunr
    icases Hunr with ⟨#HiuN, #HilN, #HimN⟩
    ihave #HilN' := HilN $$ %v3rpc.learnerReqOk
    ihave #HimN' := HimN $$ %v3rpc.learnerReqOk
    subst hRE
    -- (per-type stage B3) the gRPC run pools, from the serving stocks
    imod (etcdstart.kvServeStocks_pools srv R.E ρ.rd ⊤) $$ Hstk with ⟨#Hrp, #Hrb⟩
    ihave #Hinvs := client.srvKVInvs_of_readM ρ.kv.au srv R.E ρ.rd $$ Hrd
    ihave #Hkf : client.srvKVFacts (EtcdGrove.client.srvWEnv R (etcdstart.srvWOf R.E ρ.rd false) ρ.rd go!"127.0.0.1:23794" [] null null go!"k" null ρ.rd.kv) $$ []
    · iapply client.srvKVFacts_of_off _ ρ.rd (kvSame_refl _) hlog (by omega) rfl rfl
      iexact Hinvs
    -- (W4) the store's fact for watches: no revision writes a key twice (the rounds' puts)
    -- the watch path's server facts (R9) and the watch condition
    ihave HWok : v3rpc.srvWOk (etcdstart.srvWOf R.E ρ.rd false) R.wsl v3rpc.wsN $$ []
    · rw [hRw]
      iapply (etcdstart.srvWOk_of_up hP hR srv R.E ρ.rd cfg C (by omega))
      iframe #
    ihave #Hon := srvOnce_of_rounds
        (EtcdGrove.client.srvWEnv R (etcdstart.srvWOf R.E ρ.rd false) ρ.rd go!"127.0.0.1:23794" [] null null go!"k" null ρ.rd.kv)
        ρ.rd.kv rfl go!"v" $$ [Hkf]
    · iframe Hkf
      iapply oneValAu $$ Hinv
    ihave #Hkva := client.kvServerAt_of_is p srv C.A cid mid C.n $$ Hkvs
    rw [HCA]
    imod (etcd_watch.wk_served_nd hP (EtcdGrove.client.srvWEnv R (etcdstart.srvWOf R.E ρ.rd false) ρ.rd go!"127.0.0.1:23794" [] null null go!"k" null ρ.rd.kv) go!"127.0.0.1:23794"
        gs q p pw srv lis R.E { ρ with wait := γw } ρ.rd cid mid C.n il im iu ims is svcs regs sregs
        Hregs1 rfl rfl hRs rfl (by simp) rfl Hms.watch_impl Hregs2 rfl rfl rfl Hrf Hnd
        (by rw [sync.rwmutex.actualMaxReaders_unseal]; omega) HLv
        (EtcdGrove.client.sint_etcdMaxTxnOps HCn) Hau)
      $$ [Hgsn Hlis Hleft HWok] with ⟨Hserv, #HKV, #HWF, #HNRa⟩
    · iframe; iframe #
      isplitr; · ipureintro; exact HEany
      iintro !>
      imodintro
      iunfold idCred
      ipureintro; exact Hrb48
    imodintro
    iframe Hserv HKV HWF Hgo
    iframe HNRa
    ipureintro; rfl
  icases Hs with (%Hserr | ⟨%Hserr, %cid, %mid, %R, ⟨%hRE, #HNRa, Hgo, #HKV, #HWF⟩⟩)
  · cases serr with
    | nil => exact absurd rfl Hserr
    | ok ei => ?_
    wp_auto
    iapply HΦ; itrivial
  subst Hserr
  wp_auto
  ihave #Hregs := HKV
  -- `NewClient(clientAddr, lg)`
  icases etcdstart.srvGoRes_level0 srv $$ Hgo with ⟨Hlt, -⟩
  -- (#102) nobody stores to grpc's `EnableTracing` any more: the start is over
  ihave #Pgrpc : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc $$ []
  · iPkgInit
  imod (tracingOff_of_startOver ⊤ CoPset.subseteq_top) $$ Pgrpc Hover with #Htracing
  wp_apply (wp_NewClient go!"127.0.0.1:23794" lg
      (EtcdGrove.client.srvWEnv R (etcdstart.srvWOf R.E ρ.rd false) ρ.rd go!"127.0.0.1:23794" [] null null go!"k" null ρ.rd.kv)
      (by unfold plainEndpoint; decide) (by omega)) $$ [$Hlt] as %cl %cerr ⟨Hlt, Hcl⟩
  · iframe #
  icases Hcl with (⟨%Hcerr, #Hnc, -⟩ | %Hcfail)
  rotate_left
  · obtain ⟨Hcerr, -⟩ := Hcfail
    cases cerr with
    | nil => exact absurd rfl Hcerr
    | ok ei => ?_
    wp_auto
    iapply HΦ; itrivial
  subst Hcerr
  wp_auto
  -- the client's `KV`: a client of etcd's KV (`isKv`), from the member's registrations
  ihave #Hnc' := Hnc
  iunfold isNewClient at Hnc'
  icases Hnc' with ⟨-, -, ⟨%api, #Hkvf, #Hkvo⟩, -⟩
  imod (client.isKv_of_regs api [go!"127.0.0.1:23794"] E ρ.rd cid mid ρ.rd.kv (kvSame_refl _)
      (by omega)) $$ [Hkvo] with #Hisk
  · iframe Hkvo
    iapply client.kvRegs_one
    iexact Hregs
  imod (monoNatLbOwn_0 (GF := GF) γf) with #Hlb0
  imod v3rpc.kvLogLb_nil (GF := GF) E.γs with #HF0
  ihave #Hnil : optsAt (GF := GF) slice.nil [] $$ []
  · iunfold optsAt
    iexists ([] : List GoFunc)
    isplitl
    · iapply ownSlice_nil
    isplitl
    · ipureintro; rfl
    imodintro
    iintro %i %f %g %Hf %Hg
    simp at Hf
  -- `keys := []string{"k1", ..., "k5"}`
  wp_apply (wp_slice_literal (V := GoString) keysL)
  isplitr
  · ipureintro; rfl
  iintro %ksl ⟨Hksl, -⟩
  (try wp_auto)
  ipersist Hksl
  -- the rounds: `for _, k := range keys { ... }`
  -- the previous round's key and put's revision: none (`0`), or a round's key whose first firing
  -- is at most that revision
  ihave IH : (∃ (n : w64) (kv pk : GoString) (pr : w64),
      "i" ∷ i_ptr ↦ n ∗ "k" ∷ k_ptr ↦ kv ∗ "pk" ∷ prevKey_ptr ↦ pk ∗ "pr" ∷ prevRev_ptr ↦ pr ∗
      "#Hlb" ∷ monoNatLbOwn γf (sint.nat n) ∗
      "#Hprev" ∷ prevOk γl pk pr ∗
      "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ 5⌝ : IProp GF) $$ [i k prevKey prevRev]
  · iexists W64 0, _, _, _
    simp only [named]
    iframe
    isplitl
    · iExactEq Hlb0; rfl
    isplitl
    · iunfold prevOk; ileft; ipureintro; rfl
    ipureintro; constructor <;> decide
  wp_for IH
  have hsz5 : (go.arrayLiteralSize
      [KeyedElement none (ElementExpression go.string #(go!"k1")),
        KeyedElement none (ElementExpression go.string #(go!"k2")),
        KeyedElement none (ElementExpression go.string #(go!"k3")),
        KeyedElement none (ElementExpression go.string #(go!"k4")),
        KeyedElement none (ElementExpression go.string #(go!"k5"))]) = 5 := by
    simp [go.arrayLiteralSize]; rfl
  wp_if_destruct
  · -- a round: `k := keys[i]`
    have Hlt : sint.Z n < 5 := by simp only [hsz5] at Hif; word
    have hi : sint.nat n < keysL.length := by simp; word
    obtain ⟨kk, hk⟩ : ∃ kk, keysL[sint.nat n]? = some kk := ⟨_, List.getElem?_eq_getElem hi⟩
    simp only [hsz5]
    have Hlt5 : sint.Z n < sint.Z (W64 5) := by word
    have Hge0 : 0 ≤ sint.Z n := Hn.1
    simp only [Hlt5, Hge0, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index _ (sint.Z n) keysL DFrac.discard kk Hn.1 $$ [Hksl] as -
    · iframe Hksl; ipureintro; exact hk
    (try wp_auto)
    have hkl : kk.length ≤ 2 := by
      have : kk ∈ keysL := List.mem_of_getElem? hk
      simp [keysL] at this
      rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
    -- `pctx, pcancel := context.WithTimeout(context.Background(), etcdstart.RequestTimeout)`
    wp_apply wp_Background
    (try wp_auto)
    wp_apply (client.wp_WithTimeout_bg hWT wp_ErrAny hAs _) $$ []
      as %pctx %pcd %pcancel ⟨#Hpcancel, #Hpctx, #Hpce, -⟩
    (try wp_auto)
    -- `presp, err := cli.Put(pctx, k, value)`: round `i`'s put
    ihave #Hau := putAu_round ρ.rd γf γl γv keysL go!"v" (sint.nat n) kk hk $$ [Hinv Hlb]
    · iframe #
    wp_apply (client.client_Put_kv api ρ.rd.kv true pctx pcd kk go!"v" slice.nil
        (fun σ => iprop(□ (monoNatLbOwn γf (sint.nat n + 1) ∗
          (∃ r0, monoListIdxOwn γl (sint.nat n) r0 ∗ ⌜r0 ≤ σ.rev + 1⌝) ∗ ⌜1 ≤ σ.rev⌝)))
        (opSizeOk_opPutModel (K := 2) (E := 0) (V := 1) (optsKeep_nil _ _ _) hkl (by decide)
          (by decide))) $$ [$Hlt] as %presp %perr ⟨Hlt, Hput⟩
    · iframe #
      iunfold kvOpAu at Hau
      iunfold kvAu at Hau
      rw [show putWireOf (opPutModel kk go!"v" []) = client.putKeyOp kk go!"v" from rfl]
      iexact Hau
    -- `pcancel()`
    (try wp_auto)
    wp_apply Hpcancel
    icases Hput with (⟨%Hperr, %m, %σ, #Hm, #HQ, %Hs, #Hrv⟩ | ⟨%Hperr, -⟩)
    rotate_left
    · cases perr with
      | nil => exact absurd rfl Hperr
      | ok ei => ?_
      wp_auto
      wp_for_post
      (try wp_auto)
      iapply HΦ; itrivial
    subst Hperr
    icases HQ with ⟨#Hlb', ⟨%r0, #Hidx, %Hr0⟩, %Hσ1⟩
    -- (the read-side law, 2026-11-02) the put's revision, reached, is a lower bound of the rounds'
    -- state (`roundsInv_revLb`, with the readers' view's KV invariant)
    ihave #Hkvs := client.srvKVInvs_of_readM ρ.kv.au srv E ρ.rd $$ Hrd
    iunfold srvKVInvs at Hkvs
    icases Hkvs with ⟨#Hkvi, -⟩
    have Hrz : ((sint.nat m.hdr.revision : Nat) : Int) = sint.Z m.hdr.revision := by
      rw [Hs.1]; have := Hs.2.1.lt; unfold sint.nat; word
    imod (roundsInv_revLb ρ.rd γf γl γv keysL go!"v" (sint.nat m.hdr.revision)) $$ Hkvi Hinv []
      with #HrvLb
    · rw [Hrz]; iunfold kvRevLb at Hrv; iexact Hrv
    (try wp_auto)
    -- `presp.Header.Revision - 1`: the revision before the put's, past `0`
    ihave #Hm' := Hm
    iunfold putRespMsg at Hm'
    icases Hm' with ⟨%Hnn, %h, %ppk, #Hh, #Hhf, -⟩
    iunfold hdrFull at Hhf
    icases Hhf with ⟨%Hhn, -, -, #HrevF, -, -⟩
    (try wp_auto)
    have Hr1 : 1 ≤ sint.Z (m.hdr.revision - W64 1) := by rw [Hs.1]; have := Hs.2.1.lt; word
    -- (C3's server stage) the compaction at the cluster's retention (`1`) behind the put's revision
    ihave #Hrv1 : kvRevLbZ ρ.rd.kv (sint.Z (m.hdr.revision - W64 1) + ρ.rd.kv.cret) $$ []
    · iapply kvRevLbZ_mono ρ.rd.kv _ (sint.Z m.hdr.revision)
        (by rw [hkr]; have := Hs.2.1.lt; rw [Hs.1]; rw [Hs.1] at Hr1; word)
      iunfold kvRevLb at Hrv; iexact Hrv
    -- `cctx, ccancel := context.WithTimeout(...)`; `cli.Compact(cctx, ...)`, its outcome ignored
    wp_apply wp_Background
    (try wp_auto)
    wp_apply (client.wp_WithTimeout_bg hWT wp_ErrAny hAs _) $$ []
      as %cctx %ccd %ccancel ⟨#Hccancel, #Hcctx, #Hcce, -⟩
    (try wp_auto)
    wp_apply (client.client_Compact_kv api ρ.rd.kv true cctx ccd (m.hdr.revision - W64 1) Hr1) $$ [$Hlt] as %cresp %cerr ⟨Hlt, -⟩
    · iframe #
    (try wp_auto)
    wp_apply Hccancel
    (try wp_auto)
    -- `gctx, gcancel := context.WithTimeout(...)`; `resp, err := cli.Get(gctx, k)`
    wp_apply wp_Background
    (try wp_auto)
    wp_apply (client.wp_WithTimeout_bg hWT wp_ErrAny hAs _) $$ []
      as %gctx %gcd %gcancel ⟨#Hgcancel, #Hgctx, #Hgce, -⟩
    (try wp_auto)
    imod monoNatLbOwn_0 (GF := GF) ρ.rd.committed with #Hc0
    wp_apply (client_Get_round api go!"127.0.0.1:23794" E ρ.rd γf γl γv keysL go!"v" (sint.nat n) kk hk
        (sint.nat m.hdr.revision) (W64 0) cid mid gctx gcd slice.nil []
        (opSizeOk_opGetModel (K := 2) (E := 0) (V := 0) (optsKeep_nil _ _ _) hkl (by decide)))
        $$ [$Hlt] as %gresp %gerr ⟨Hlt, Hget⟩
    · iframe #
      iunfold committedAtLeast; ileft
      iExactEq Hc0; rfl
    (try wp_auto)
    wp_apply Hgcancel
    icases Hget with (⟨%Hgerr, %mg, #Hmg, ⟨%Hv, %Hgrev⟩⟩ | %Hgfail)
    rotate_left
    · obtain ⟨Hgerr, -⟩ := Hgfail
      cases gerr with
      | nil => exact absurd rfl Hgerr
      | ok ei => ?_
      wp_auto
      wp_for_post
      (try wp_auto)
      iapply HΦ; itrivial
    subst Hgerr
    (try wp_auto)
    iunfold rangeRespMsg at Hmg
    icases Hmg with ⟨%Hnn', %h', %sl, %ps, #Hh', #Hhf', #Hkvf', #Hsl, #Hkvs, #Hmore, #Hcount⟩
    -- the reply's first key-value holds `v`
    obtain ⟨kv0, Hkv0, Hval0⟩ : ∃ kv0, mg.kvs[0]? = some kv0 ∧ kv0.value = go!"v" := by
      cases h : mg.kvs with
      | nil => simp [h] at Hv
      | cons x xs => simp [h] at Hv; exact ⟨x, rfl, Hv⟩
    iunfold txn.kvsIs at Hkvs
    icases Hkvs with ⟨%Hlen, #Hall⟩
    obtain ⟨p0, Hp0⟩ : ∃ p0, ps[0]? = some p0 := by
      have : 0 < ps.length := by
        rw [Hlen]
        cases h : mg.kvs with
        | nil => simp [h] at Hkv0
        | cons x xs => simp
      exact ⟨ps[0], List.getElem?_eq_getElem this⟩
    ihave #Hkv0' := Hall $$ %0 %p0 %kv0 %Hp0 %Hkv0
    iunfold txn.kvIs at Hkv0'
    icases Hkv0' with ⟨%kSl, %vSl, -, -, -, -, -, #HvF, #HvS, -⟩
    ihave %Hsll := ownSlice_len _ _ _ $$ Hsl
    have Hne : decide (sl.len = W64 0) = false := by
      rw [decide_eq_false_iff_not]
      intro h
      have hl := Hsll.1
      rw [h] at hl
      have : 0 < ps.length := List.length_pos_of_mem (List.mem_of_getElem? Hp0)
      rw [hl] at this
      exact absurd this (by decide)
    wp_auto
    simp only [Hne]
    wp_auto
    have Hbnd0 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z sl.len := by
      have := Hsll.1
      have : 0 < ps.length := List.length_pos_of_mem (List.mem_of_getElem? Hp0)
      constructor <;> word
    simp only [Hbnd0, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index _ (sint.Z (W64 0)) _ DFrac.discard p0 Hbnd0.1 $$ [Hsl] as -
    · iframe Hsl; ipureintro; exact Hp0
    wp_apply wp_bytes_to_string vSl kv0.value DFrac.discard $$ [HvS] as -
    · iframe #
    rw [Hval0]
    -- (the read-side law, 2026-11-02) `resp.Header.Revision < presp.Header.Revision` is false: the
    -- get read at a revision at least the put's (`client_Get_round`'s bound)
    iunfold hdrFull at Hhf'
    icases Hhf' with ⟨%Hhn', -, -, #HrevF', -, -⟩
    have Hnlt : ¬ sint.Z mg.hdr.revision < sint.Z m.hdr.revision := by
      rw [← Hrz]; omega
    wp_auto
    try simp only [Hnlt, decide_false, ↓reduceIte]
    wp_auto
    -- the previous round's key and revision, for the next round: this round's
    ihave #Hprev' : prevOk γl kk m.hdr.revision $$ []
    · iunfold prevOk
      iright
      iexists sint.nat n, r0
      iframe Hidx
      ipureintro
      refine ⟨hk, ?_, ?_, hkl⟩ <;> (rw [Hs.1]; have := Hs.2.1.lt; word)
    -- `if prevRev != 0`: the get of the previous round's key at its put's revision
    iunfold prevOk at Hprev
    icases Hprev with (%Hpr0 | ⟨%j, %rj, %Hj, #Hidxj⟩)
    · subst Hpr0
      wp_auto
      -- the next round
      wp_for_post
      iframe
      iexists n + W64 1, kk, kk, m.hdr.revision
      simp only [named]
      iframe
      isplitl
      · rw [show sint.nat (n + W64 1) = sint.nat n + 1 by word]; iexact Hlb'
      isplitl
      · iexact Hprev'
      ipureintro; constructor <;> word
    obtain ⟨Hjk, Hrj, Hpr1, Hpkl⟩ := Hj
    have Hpr : pr ≠ W64 0 := by intro h; rw [h] at Hpr1; exact absurd Hpr1 (by decide)
    simp only [Hpr, decide_false]
    wp_auto
    -- `octx, ocancel := context.WithTimeout(...)`
    wp_apply wp_Background
    (try wp_auto)
    wp_apply (client.wp_WithTimeout_bg hWT wp_ErrAny hAs _) $$ []
      as %octx %ocd %ocancel ⟨#Hocancel, #Hoctx, #Hoce, -⟩
    (try wp_auto)
    -- `oresp, err := cli.Get(octx, prevKey, clientv3.WithRev(prevRev))`
    wp_apply wp_WithRev pr as %fr #Hfr
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %osl ⟨Hosl, -⟩
    ipersist Hosl
    (try wp_auto)
    generalize hosl : slice.mk osl _ _ = optsSl
    ihave #Hopts : optsAt optsSl ([withRevM pr] : List (OpFull → OpFull)) $$ []
    · iunfold optsAt
      iexists _
      iframe Hosl
      isplitr
      · ipureintro; rfl
      imodintro
      iintro %i %f %g %Hf %Hg
      rcases i with _ | i
      · cases Hf; cases Hg; iexact Hfr
      · simp at Hf
    ihave #Hau' := getAtAu_round ρ.rd γf γl γv keysL go!"v" j rj pk Hjk $$ [Hinv Hidxj]
    · iframe #
    wp_apply (client.client_Get_kv api ρ.rd.kv true octx ocd pk pr optsSl
        (fun σ => iprop(⌜∀ r, rj ≤ r → r ≤ σ.rev →
          (mvcc.findKey pk (σ.at r).kvs).map EtcdKv.value = some go!"v"⌝))
        (opSizeOk_opGetModel (K := 2) (E := 0) (V := 0)
          (optsKeep_cons (withRevM_keep pr) (optsKeep_nil _ _ _)) Hpkl (by decide))) $$ [$Hlt]
      as %oresp %oerr ⟨Hlt, Hog⟩
    · iframe #
    (try wp_auto)
    wp_apply Hocancel
    icases Hog with (⟨%Hoerr, %mo, %σo, #Hmo, %HQo, %Hso⟩ | ⟨%Hoerr, -⟩)
    rotate_left
    · -- an error (`ErrCompacted` among them): no check
      cases oerr with
      | nil => exact absurd rfl Hoerr.1
      | ok ei => ?_
      wp_auto
      -- the next round
      wp_for_post
      iframe
      iexists n + W64 1, kk, kk, m.hdr.revision
      simp only [named]
      iframe
      isplitl
      · rw [show sint.nat (n + W64 1) = sint.nat n + 1 by word]; iexact Hlb'
      isplitl
      · iexact Hprev'
      ipureintro; constructor <;> word
    subst Hoerr
    (try wp_auto)
    -- the reply is the previous key's at revision `prevRev`, at `v` (the invariant's history)
    have Hvo : mo.kvs.head?.map EtcdKv.value = some go!"v" := by
      obtain ⟨Hle, Hkvs⟩ := Hso
      have hrr : σo.readRev pr = sint.nat pr := by
        unfold KVState.readRev; rw [if_neg (by omega)]
      have hpn : (sint.nat pr : Int) = sint.Z pr := by
        show ((sint.Z pr).toNat : Int) = sint.Z pr; omega
      have hv := HQo (sint.nat pr) (by omega) (by omega)
      obtain ⟨kv, hkv, hval⟩ : ∃ kv, mvcc.findKey pk (σo.at (sint.nat pr)).kvs = some kv ∧
          kv.value = go!"v" := by
        cases h : mvcc.findKey pk (σo.at (sint.nat pr)).kvs with
        | none => simp [h] at hv
        | some x => simp [h] at hv; exact ⟨x, rfl, hv⟩
      rw [Hkvs, hrr, client.filter_key_of_findKey pk _ (KVStore.kvs_sorted _) kv hkv]
      simp [hval]
    iunfold rangeRespMsg at Hmo
    icases Hmo with ⟨%Hnno, %ho, %slo, %ps, #Hho, #Hhfo, #Hkvfo, #Hslo, #Hkvso, #Hmoreo, #Hcounto⟩
    -- the reply's first key-value holds `v`
    obtain ⟨kv1, Hkv1, Hval1⟩ : ∃ kv1, mo.kvs[0]? = some kv1 ∧ kv1.value = go!"v" := by
      cases h : mo.kvs with
      | nil => simp [h] at Hvo
      | cons x xs => simp [h] at Hvo; exact ⟨x, rfl, Hvo⟩
    iunfold txn.kvsIs at Hkvso
    icases Hkvso with ⟨%Hleno, #Hallo⟩
    obtain ⟨p1, Hp1⟩ : ∃ p1, ps[0]? = some p1 := by
      have : 0 < ps.length := by
        rw [Hleno]
        cases h : mo.kvs with
        | nil => simp [h] at Hkv1
        | cons x xs => simp
      exact ⟨ps[0], List.getElem?_eq_getElem this⟩
    ihave #Hkv1' := Hallo $$ %0 %p1 %kv1 %Hp1 %Hkv1
    iunfold txn.kvIs at Hkv1'
    icases Hkv1' with ⟨%kSlo, %vSlo, -, -, -, -, -, #HvFo, #HvSo, -⟩
    ihave %Hsllo := ownSlice_len _ _ _ $$ Hslo
    have Hneo : decide (slo.len = W64 0) = false := by
      rw [decide_eq_false_iff_not]
      intro h
      have hl := Hsllo.1
      rw [h] at hl
      have : 0 < ps.length := List.length_pos_of_mem (List.mem_of_getElem? Hp1)
      rw [hl] at this
      exact absurd this (by decide)
    wp_auto
    simp only [Hneo]
    wp_auto
    have Hbnd1 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z slo.len := by
      have := Hsllo.1
      have : 0 < ps.length := List.length_pos_of_mem (List.mem_of_getElem? Hp1)
      constructor <;> word
    simp only [Hbnd1, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index _ (sint.Z (W64 0)) _ DFrac.discard p1 Hbnd1.1 $$ [Hslo] as -
    · iframe Hslo; ipureintro; exact Hp1
    wp_apply wp_bytes_to_string vSlo kv1.value DFrac.discard $$ [HvSo] as -
    · iframe #
    rw [Hval1]
    wp_auto
    -- the next round
    wp_for_post
    iframe
    iexists n + W64 1, kk, kk, m.hdr.revision
    simp only [named]
    iframe
    isplitl
    · rw [show sint.nat (n + W64 1) = sint.nat n + 1 by word]; iexact Hlb'
    isplitl
    · iexact Hprev'
    ipureintro; constructor <;> word
  · -- the rounds are done
    (try wp_auto)
    -- `if prevRev == 0 { return }`
    wp_if_destruct
    · (try wp_auto)
      iapply HΦ; itrivial
    -- (watches across a compaction, W4) the last round's key: one of the rounds'
    iunfold prevOk at Hprev
    icases Hprev with (%H0 | ⟨%j, %r0, %Hj, -⟩)
    · exact absurd H0 (by simpa using Hif)
    obtain ⟨hkj, -, -, hpkl⟩ := Hj
    -- the client's `Watcher`, with the watch server's facts (D19f)
    ihave ⟨%w, %conn, %wc, %lgw, %ics, #HWf, #Hcw⟩ := isNewClient_watcher wp_ErrAny hAs cl
      [go!"127.0.0.1:23794"] (EtcdGrove.client.srvWEnv R (etcdstart.srvWOf R.E ρ.rd false) ρ.rd go!"127.0.0.1:23794" [] null null go!"k" null ρ.rd.kv) rfl rfl rfl rfl $$ [Pcli Ppb Pctx Hnc HWF]
    · iframe #
    (try wp_auto)
    -- `wctx, wcancel := context.WithCancel(context.Background())`
    wp_apply context.wp_Background
    wp_apply context.wp_WithCancel_Background iprop(True) $$ [$Pctx $Hcci]
      as %wctx %γctx %wcancel ⟨#Hwcancel, #Hwctx, -, #wctxFrom⟩
    ihave #wctxO := metadata.outgoingCtxOkC_bgFrom wctx $$ wctxFrom
    ihave #wctxM := metadata.outMD_bgFrom wctx $$ wctxFrom
    (try wp_auto)
    -- the watch's option, `WithRev(2)`
    wp_apply wp_WithRev (W64 2) as %f2 #Hf2
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %osl ⟨Hosl, -⟩
    ipersist Hosl
    (try wp_auto)
    generalize hosl : slice.mk osl _ _ = optsSl
    ihave #Hopts : optsAt optsSl ([withRevM (W64 2)] : List (OpFull → OpFull)) $$ []
    · iunfold optsAt
      iexists _
      iframe Hosl
      isplitr
      · ipureintro; rfl
      imodintro
      iintro %i %f %g %Hf %Hg
      rcases i with _ | i
      · cases Hf; cases Hg; iexact Hf2
      · simp at Hf
    -- the rounds' read update: every revision one put of `v`
    ihave #Hau := oneValAu ρ.rd γf γl γv keysL go!"v" $$ Hinv
    iunfold kvReadAu at Hau
    iunfold kvAu at Hau
    -- `wch := cli.Watcher.Watch(wctx, prevKey, clientv3.WithRev(2))`
    have wp_WatchF := wp_Watch false
    simp only [Bool.false_eq_true, ↓reduceIte] at wp_WatchF
    wp_apply (wp_WatchF w _ ρ.rd.kv wctx
        ({ Values := ∅, Deadline := none, Done_gn := γctx, PDone := iprop(True) } :
          context.ContextDesc (IProp GF)) none
        pk optsSl ([withRevM (W64 2)] : List (OpFull → OpFull)) (W64 2)
        (fun σ => iprop(⌜oneValW go!"v" σ.changes⌝)) 0) $$ [] as %wch %γw ⟨#Hsp, Hcons, Hcur⟩
    · iframe #
      isplitr
      · ipureintro; rfl
      isplitr
      · iapply EtcdGrove.context.watchCtx_of_isContext; isplitl [] <;> iassumption
      isplitr
      · ipureintro
        refine ⟨?_, ?_, by decide, ?_⟩
        · simp [opWatchModel, opFold, OpFull.getInit, withRevM, OpFull.isRangeWatchP, OpFull.newOp,
            OpModel.zero]
        · simp [opWatchPanics, OpFull.watchPanics, opWatchModel, opFold, OpFull.getInit, withRevM,
            OpFull.newOp, OpModel.zero]
        · unfold watchSizeOk
          simp [opWatchModel, opFold, OpFull.getInit, withRevM, OpFull.newOp, OpModel.zero]
          omega
      iintro !> %h
      exact absurd h.2 (Nat.lt_irrefl 0)
    ihave #Hwch := etcdstart.isRespChan_of_state wch _ γw _ (fun σ => iprop(⌜oneValW go!"v" σ.changes⌝)) _
      $$ Hsp
    (try wp_auto)
    ihave Hcons : etcdWatchConsumer γw 0 (W64 2 - W64 1) $$ [Hcons Hcur]
    · unfold etcdWatchConsumer
      iexists []
      iframe Hcons Hcur
      ipureintro; rfl
    -- `evs, ok := etcdstart.Collect(wch, prevRev)`: every event of value `v`
    wp_apply (wp_Collect (etcdstart.stateOk (opWatchModel pk ([withRevM (W64 2)] : List (OpFull → OpFull))).watchNorm (fun σ => iprop(⌜oneValW go!"v" σ.changes⌝)))
        (fun _ _ => True) (fun _ e => iprop(⌜e.Val' = go!"v"⌝)) iprop(True)
        wch γw pr (W64 2 - W64 1) trivial (fun _ _ _ _ => inferInstance)
        (fun c c' v r => etcdstart.stateOk_closeErr _ _ c c' v r)
        (fun n c c' v r hne _ => by
          iintro - Hok
          imod (resp_val (opWatchModel pk ([withRevM (W64 2)] : List (OpFull → OpFull))).watchNorm go!"v" c c' v r hne) $$ Hok with #Hv
          imodintro
          isplitr
          · ipureintro; trivial
          iintro !> %j' %e %hj
          ihave ⟨%kvv, #Hk, %Hval⟩ := Hv $$ %j' %e %hj
          iexists kvv
          iframe Hk
          ipureintro; simp [etcdstart.evWev, Hval])) $$ [Hcons]
      as %esl %ok Hcol
    · iframe; iframe #
      iintro !>; itrivial
    (try wp_auto)
    wp_apply Hwcancel $$ [] as -
    · itrivial
    (try wp_auto)
    cases ok
    · (try wp_auto)
      -- (C3's watch side) `checkCompactRev(cli, prevKey)`
      wp_apply (wp_checkCompactRev cl pk R E ρ.rd cid mid γf γl γv keysL go!"v" hpkl hkr hAs) $$ [$Hlt] as ⟨Hlt, Hpost⟩
      · iframe #
        ihave #Hkvs := client.srvKVInvs_of_readM ρ.kv.au srv E ρ.rd $$ Hrd
        iunfold srvKVInvs at Hkvs
        icases Hkvs with ⟨#Hkvi, -⟩
        iexact Hkvi
      iapply HΦ; itrivial
    ihave ⟨%evs, Hes, -, #Hall⟩ := Hcol $$ %rfl
    (try wp_auto)
    -- `for _, e := range evs { if e.Val != value { panic(...) } }`: every event of value `v`
    imod ownSlice_persist _ _ _ $$ Hes with #Hes
    ihave %Hlen := ownSlice_len $$ Hes
    ihave IE : (∃ (n : w64) (ev : etcdstart.wev), "i" ∷ i_ptr ↦ n ∗ "e" ∷ e_ptr ↦ ev ∗
        "%Hn" ∷ ⌜0 ≤ sint.Z n⌝ : IProp GF) $$ [i e]
    · iexists W64 0, _
      simp only [named]
      iframe
      ipureintro; decide
    wp_for IE
    wp_if_destruct
    · -- an event: its value is `v`
      have Hlt : sint.nat n < evs.length := by rw [Hlen.1]; word
      obtain ⟨ev, hev⟩ : ∃ ev, evs[sint.nat n]? = some ev :=
        ⟨_, List.getElem?_eq_getElem Hlt⟩
      have Hbnd : 0 ≤ sint.Z n ∧ sint.Z n < sint.Z esl.len := ⟨Hn, by word⟩
      simp only [Hbnd, _root_.and_self, ↓reduceIte]
      wp_apply wp_load_slice_index _ (sint.Z n) evs DFrac.discard ev Hn $$ [Hes] as -
      · iframe Hes; ipureintro; exact hev
      (try wp_auto)
      ihave %Hv := Hall $$ %(sint.nat n) %ev %hev
      rw [Hv]
      (try wp_auto)
      wp_for_post
      iframe
      iexists n + W64 1, ev
      simp only [named]
      iframe
      ipureintro; word
    · (try wp_auto)
      -- (C3's watch side) `checkCompactRev(cli, prevKey)`
      wp_apply (wp_checkCompactRev cl pk R E ρ.rd cid mid γf γl γv keysL go!"v" hpkl hkr hAs) $$ [$Hlt] as ⟨Hlt, Hpost⟩
      · iframe #
        ihave #Hkvs := client.srvKVInvs_of_readM ρ.kv.au srv E ρ.rd $$ Hrd
        iunfold srvKVInvs at Hkvs
        icases Hkvs with ⟨#Hkvi, -⟩
        iexact Hkvi
      iapply HΦ; itrivial

end proof

end etcd_compactwatch
end EtcdGrove
end Perennial
