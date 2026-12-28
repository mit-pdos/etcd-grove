/- Lean-first (no Rocq counterpart).

**The auth-off `Watch` entry's facts of a real member** (#84 part 2, `Serve_dist.servesOff.law`'s Watch entry,
2026-12-05; `notes/p2-serve.md` §6): what `etcdWatchSvc`'s entry asks beyond the run contract
(`v3rpc.etcd_watch_served_chain`, linked), from the member's own resources.
* `watchDnT_true`: a response's content at a TLS fact gives it at `True` (the fact is a disjunct of
  `infoBoundT`): the handler's `watchDn` (at `srvTLSId`) gives the entry's `watchDnT (fun _ => True)`.
* `watchUp_zero`: the entry's request content `watchUpV` (a create's bound `0`) gives the handler's `watchUp R`, given
  `authPubLbM R.E.authMode 0`.
(No-mode N3 m5a, 2026-12-06: the members run their auth store, `.on γa`, kept disabled; until then these were
`watchDnT_off`/`watchUp_off`, at an auth-off tag.)
* `watchSrvAtV_of_member`: the member's watch server and facts (`srvWOf E γr false`) bound to a view's KV names
  `γk` congruent to the member's (`kvCongr`): the fire law by `srvKVCoreM_fire` (at `γk.st = γr.kv.st`), the
  compaction law by `kvCmpPermit_same`, `histLb`'s persistence by its instance, the tag's mode from
  `isWatchServer`'s `watchSrvOk` (at `.on γa`, `isServerReadM_authOn`), and (#92 watchdist, 2026-12-10) the entry's
  certified-log laws and list `W.nlog` (`srvWOf_entryLaws`: `srvApi.histLb`'s definition, `histLb_pure`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.ServeOffLaws
public import Proof.go_etcd_io.etcd.client.v3.WatchFire
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.WatchSrv

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section tls
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

theorem watchAuthedT_true (tag : GName) (T : IProp GF) (tok : Option GoString) (n : Nat)
    (key rangeEnd : GoString) :
    v3rpc.watchAuthedT tag T tok n key rangeEnd ⊢ v3rpc.watchAuthedT tag iprop(True) tok n key rangeEnd := by
  iintro H
  iunfold v3rpc.watchAuthedT at H
  icases H with ⟨%M, %info, #HtM, Hc, -⟩
  iunfold v3rpc.watchAuthedT
  iexists M, info
  iframe HtM Hc
  iintro !> %_
  iunfold v3rpc.infoBoundT
  iright; iright
  itrivial

theorem ctrlWatcherT_true (T : Loc → IProp GF) (r : v3rpc.WRun GF) (tok : Option GoString)
    (req : v3rpc.WatchReqM) (m : v3rpc.WatchRespM) :
    v3rpc.ctrlWatcherT T r tok req m ⊢ v3rpc.ctrlWatcherT (fun _ => iprop(True)) r tok req m := by
  cases req with
  | create c =>
    unfold v3rpc.ctrlWatcherT
    cases hc : m.canceled
    · simp only [Bool.false_eq_true, ↓reduceIte]
      iintro H
      icases H with ⟨%i, H1, H2, H3, H4, H5, H6, Ha⟩
      iexists i
      iframe H1 H2 H3 H4 H5 H6
      iapply (watchAuthedT_true r.srv.tag (T r.srv.s)) $$ Ha
    · simp only [↓reduceIte]
      iintro H
      iexact H
  | cancel _ => unfold v3rpc.ctrlWatcherT; iintro H; iexact H
  | progress => unfold v3rpc.ctrlWatcherT; iintro H; iexact H
  | other => unfold v3rpc.ctrlWatcherT; iintro H; iexact H

theorem ctrlOkT_true (T : Loc → IProp GF) (r : v3rpc.WRun GF) (tok : Option GoString)
    (m : v3rpc.WatchRespM) :
    v3rpc.ctrlOkT T r tok m ⊢ v3rpc.ctrlOkT (fun _ => iprop(True)) r tok m := by
  iintro H
  iunfold v3rpc.ctrlOkT at H
  icases H with ⟨%i, %req, Hup, Hans, Hw, Ha⟩
  iunfold v3rpc.ctrlOkT
  iexists i, req
  iframe Hup Hans Ha
  iapply (ctrlWatcherT_true T r tok req m) $$ Hw

theorem watchDnT_true (T : Loc → IProp GF) (γs : StreamNames) (R : v3rpc.WSrv GF) (W : v3rpc.SrvW GF)
    (tok : Option GoString) (j : Nat) (m : v3rpc.WatchRespM) :
    v3rpc.watchDnT T γs R W tok j m ⊢ v3rpc.watchDnT (fun _ => iprop(True)) γs R W tok j m := by
  iintro H
  iunfold v3rpc.watchDnT at H
  icases H with ⟨%r, %Hr, Haux, Hids, Hcase⟩
  obtain ⟨hs, hW, hγ⟩ := Hr
  subst hs
  iunfold v3rpc.watchDnT
  iexists r
  isplitr
  · ipureintro; exact ⟨rfl, hW, hγ⟩
  iframe Haux Hids
  icases Hcase with (⟨Hsrc, Hok, Hca, Hdn⟩ | Hm)
  · ileft
    iframe Hsrc Hca Hdn
    iapply (ctrlOkT_true T r tok m) $$ Hok
  · iright
    iexact Hm

/-- The entry's request content gives the handler's, given the server's published auth revision's lower bound
`0` (a create's bound is `0`, `watchUpV`). -/
theorem watchUp_zero (R : v3rpc.WSrv GF) (i : Nat) (m : v3rpc.WatchReqM) :
    □ auth.authPubLbM R.E.authMode 0 ⊢ watchUpV (GF := GF) i m -∗ v3rpc.watchUp R i m := by
  unfold watchUpV v3rpc.watchUp
  iintro #Hpub %Hok
  obtain ⟨Hok, Hb⟩ := Hok
  isplitr
  · ipureintro; exact Hok
  cases m with
  | create c =>
    simp only at Hb
    simp only [Hb]
    iexact Hpub
  | cancel _ => itrivial
  | progress => itrivial
  | other => itrivial

end tls

section member
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- **A member's certified-log laws the entry asks** (#92 watchdist, 2026-12-10; `watchSrvAtV`'s last four):
`srvApi.histLb`'s prefix closure, its model facts (`histLb_pure`; #92 watchdist G1, `histLb_noDup`: each key written
at most once a revision, by the fork's `checkIntervals` fix `a86c6b486` and the KV invariant's `logShapeOn`), `crevOk`'s persistence, and its first conjunct
(the store's notified log, `E.γs.nlog`, the facts' `nlog`). -/
theorem srvWOf_entryLaws (hrb : receiptBound GF ≤ 2 ^ 62) (E : apply.AEnv GF) (γr : ReadNames) (on : Bool) :
    ⊢ ((□ ∀ (L L' : mvcc.Log), ⌜L' <+: L⌝ -∗ (etcdstart.srvWOf E γr on).histLb L -∗
          (etcdstart.srvWOf E γr on).histLb L') ∗
        (□ ∀ L : mvcc.Log, (etcdstart.srvWOf E γr on).histLb L -∗ ⌜mvcc.LogWf' L ∧ L.length < 2 ^ 63 ∧
          txn.LogSmall L ∧ mvcc.LogPutsLe etcdKeyMax L ∧ txn.NoDupKeysPerRev L⌝) ∗
        (□ ∀ c : Int, (etcdstart.srvWOf E γr on).crevOk c -∗ □ (etcdstart.srvWOf E γr on).crevOk c) ∗
        (□ ∀ L : mvcc.Log, (etcdstart.srvWOf E γr on).histLb L -∗
          monoListLbOwn (etcdstart.srvWOf E γr on).nlog L) : IProp GF) := by
  simp only [etcdstart.srvWOf]
  isplitr
  · iintro !> %L %L' %hp #H
    iunfold srvApi.histLb at H
    iunfold srvApi.histLb
    icases H with ⟨#Hl, %L'', %hL'', #Hx, #Hrc, %Hlen⟩
    isplitl
    · iapply monoListLbOwn_le L' hp $$ Hl
    iexists L''
    iframe Hx Hrc
    isplitl
    · ipureintro; exact ⟨hp.trans hL''.1, hL''.2⟩
    · ipureintro; exact Hlen
  isplitr
  · iintro !> %L #H
    ihave %h1 := srvApi.histLb_pure hrb γr on E.γs L $$ H
    ihave %h2 := srvApi.histLb_noDup γr on E.γs L $$ H
    ipureintro
    exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, h2⟩
  isplitr
  · iintro !> %c #H; iexact H
  iintro !> %L #H
  iunfold srvApi.histLb at H
  icases H with ⟨#Hl, -⟩
  iexact Hl

/-- **A member's watch server and facts, bound to a view's KV names** (see the file header): a member of a
deployment with auth off (its read view at `false`), whose store runs at `.on γa`. -/
theorem watchSrvAtV_of_member (γk : KVNames) (mid : w64) (s pw : Loc) (E : apply.AEnv GF)
    (γr : ReadNames) (R : v3rpc.WSrv GF) (hmid : R.mid = mid) (hRE : R.E = E)
    (hk : kvCongr γr.kv γk) (hrb : receiptBound GF ≤ 2 ^ 62) :
    isServerReadM false s E γr ∗ v3rpc.isWatchServer pw R ⊢
      watchSrvAtV γk mid R (etcdstart.srvWOf E γr false) := by
  iintro ⟨#Hrd, #Hw⟩
  ihave #Hc := srvKVCoreM_of_readM false s E γr $$ Hrd
  ihave %hau := isServerReadM_au false s E γr $$ Hrd
  ihave %hM := isServerReadM_authOn false s E γr $$ Hrd
  obtain ⟨γa, hon⟩ := hM
  iunfold v3rpc.isWatchServer at Hw
  icases Hw with ⟨-, -, -, -, -, -, -, -, -, #Hwso⟩
  iunfold v3rpc.watchSrvOk at Hwso
  icases Hwso with ⟨-, -, -, #Htag, -⟩
  have hks : kvSame γr.kv γk := by
    obtain ⟨h1, h2, h3, h4, -, -, h7, h8, -, -, -, -, -, -, -, -, -, h18⟩ := hk
    exact ⟨h1, h2, h3, h4, h7, h8, h18⟩
  unfold watchSrvAtV
  isplitr
  · ipureintro; exact hmid
  isplitr
  · iexists γa
    isplitr
    · ipureintro; rw [hRE, hon]
    rw [← hon, ← hRE]; iexact Htag
  isplitr
  · simp only [etcdstart.srvWOf]
    iintro !> %L %Q #HL #Hau
    iunfold srvApi.histLb at HL
    icases HL with ⟨-, %L', %HL', #Hx, -⟩
    ihave %HNx := srvKVCoreM_Nx false E γr $$ Hc
    ihave Hx' : E.Nx L' $$ []
    · rw [HNx]; iexact Hx
    imod srvKVCoreM_fire false E γr γk hk.1.symm hau L' Q $$ Hc Hx' Hau with ⟨%C, %lt, -, #HQ, %HC⟩
    imodintro
    iexists C, lt
    iframe HQ
    ipureintro; exact HL'.1.trans HC
  isplitr
  · simp only [etcdstart.srvWOf]
    iintro !> %c Hc'
    iunfold srvApi.crevOk at Hc'
    iunfold kvCpAt at Hc'
    icases Hc' with ⟨Hc', -⟩
    iunfold kvCpOk at Hc'
    rw [← kvCmpPermit_same γr.kv γk hks]
    iexact Hc'
  isplitr
  · simp only [etcdstart.srvWOf]
    iintro !> %L #H
    iintro !>
    iexact H
  iapply (srvWOf_entryLaws hrb E γr false)

/-- The handler's response content (`watchDn`, at the server's TLS fact) is the entry's (`watchDnT` at `True`). -/
theorem watchDn_true (γs : StreamNames) (R : v3rpc.WSrv GF) (W : v3rpc.SrvW GF) (tok : Option GoString) (j : Nat)
    (m : v3rpc.WatchRespM) :
    v3rpc.watchDn γs R W tok j m ⊢ v3rpc.watchDnT (fun _ => iprop(True)) γs R W tok j m := by
  rw [v3rpc.watchDn_eq]
  exact watchDnT_true _ γs R W tok j m

end member

end etcd_dist
end EtcdGrove
end Perennial
