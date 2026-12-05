/- Lean-first (no Rocq counterpart).

**The auth-off `Watch` entry's facts of a real member** (#84 part 2, `Serve_dist.servesOff.law`'s Watch entry,
2026-12-05; `notes/p2-serve.md` §6): what `etcdWatchSvc`'s entry asks beyond the run contract
(`v3rpc.etcd_watch_served_chain`, linked), from the member's own resources.
* `watchDnT_off`: at an auth-off server tag, a response's content does not depend on the TLS fact (`watchAuthedT`
  reads it only under `M.isOn = true`, and the tag fixes `M = .off`): the handler's `watchDn` (at `srvTLSId`) gives
  the entry's `watchDnT (fun _ => True)`.
* `watchUp_off`: the entry's request content `watchUpV` gives the handler's `watchUp R` at an auth-off `R`.
* `watchSrvAtV_of_member`: the member's watch server and facts (`srvWOf E γr false`) bound to a view's KV names
  `γk` congruent to the member's (`kvCongr`): the fire law by `srvKVCoreM_fire` (at `γk.st = γr.kv.st`), the
  compaction law by `kvCmpPermit_same`, `histLb`'s persistence by its instance, the tag's mode from
  `isWatchServer`'s `watchSrvOk`.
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

theorem watchAuthedT_off (tag : GName) (T T' : IProp GF) (tok : Option GoString) (n : Nat)
    (key rangeEnd : GoString) :
    auth.modeTag tag .off ⊢ v3rpc.watchAuthedT tag T tok n key rangeEnd -∗
      v3rpc.watchAuthedT tag T' tok n key rangeEnd := by
  iintro #Ht H
  iunfold v3rpc.watchAuthedT at H
  icases H with ⟨%M, %info, #HtM, Hc, -⟩
  ihave %HM := auth.modeTag_agree tag .off M $$ Ht HtM
  subst HM
  iunfold v3rpc.watchAuthedT
  iexists .off, info
  iframe HtM Hc
  iintro !> %h
  exact absurd h (by decide)

theorem ctrlWatcherT_off (T T' : Loc → IProp GF) (r : v3rpc.WRun GF) (tok : Option GoString)
    (req : v3rpc.WatchReqM) (m : v3rpc.WatchRespM) :
    auth.modeTag r.srv.tag .off ⊢ v3rpc.ctrlWatcherT T r tok req m -∗ v3rpc.ctrlWatcherT T' r tok req m := by
  cases req with
  | create c =>
    unfold v3rpc.ctrlWatcherT
    cases hc : m.canceled
    · simp only [Bool.false_eq_true, ↓reduceIte]
      iintro #Ht H
      icases H with ⟨%i, H1, H2, H3, H4, H5, H6, Ha⟩
      iexists i
      iframe H1 H2 H3 H4 H5 H6
      iapply (watchAuthedT_off r.srv.tag (T r.srv.s) (T' r.srv.s)) $$ Ht Ha
    · simp only [↓reduceIte]
      iintro _ H
      iexact H
  | cancel _ => unfold v3rpc.ctrlWatcherT; iintro _ H; iexact H
  | progress => unfold v3rpc.ctrlWatcherT; iintro _ H; iexact H
  | other => unfold v3rpc.ctrlWatcherT; iintro _ H; iexact H

theorem ctrlOkT_off (T T' : Loc → IProp GF) (r : v3rpc.WRun GF) (tok : Option GoString)
    (m : v3rpc.WatchRespM) :
    auth.modeTag r.srv.tag .off ⊢ v3rpc.ctrlOkT T r tok m -∗ v3rpc.ctrlOkT T' r tok m := by
  iintro #Ht H
  iunfold v3rpc.ctrlOkT at H
  icases H with ⟨%i, %req, Hup, Hans, Hw, Ha⟩
  iunfold v3rpc.ctrlOkT
  iexists i, req
  iframe Hup Hans Ha
  iapply (ctrlWatcherT_off T T' r tok req m) $$ Ht Hw

theorem watchDnT_off (T T' : Loc → IProp GF) (γs : StreamNames) (R : v3rpc.WSrv GF) (W : v3rpc.SrvW GF)
    (tok : Option GoString) (j : Nat) (m : v3rpc.WatchRespM) :
    auth.modeTag R.tag .off ⊢ v3rpc.watchDnT T γs R W tok j m -∗ v3rpc.watchDnT T' γs R W tok j m := by
  iintro #Ht H
  iunfold v3rpc.watchDnT at H
  icases H with ⟨%r, %Hr, Haux, Hids, Hcase⟩
  obtain ⟨hs, hW, hγ⟩ := Hr
  subst hs
  iunfold v3rpc.watchDnT
  iexists r
  isplitr
  · ipureintro; exact ⟨rfl, hW, hγ⟩
  iframe Haux Hids
  icases Hcase with (⟨Hsrc, Hok, Hca⟩ | Hm)
  · ileft
    iframe Hsrc Hca
    iapply (ctrlOkT_off T T' r tok m) $$ Ht Hok
  · iright
    iexact Hm

/-- The entry's request content gives the handler's at an auth-off server. -/
theorem watchUp_off (R : v3rpc.WSrv GF) (h : R.E.authMode = .off) (i : Nat) (m : v3rpc.WatchReqM) :
    watchUpV (GF := GF) i m ⊢ v3rpc.watchUp R i m := by
  unfold watchUpV v3rpc.watchUp
  iintro %Hok
  isplitr
  · ipureintro; exact Hok
  cases m with
  | create c =>
    simp only [h]
    unfold auth.authPubLbM
    iintro !>
    itrivial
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

/-- **A member's watch server and facts, bound to a view's KV names** (see the file header). -/
theorem watchSrvAtV_of_member (γk : KVNames) (mid : w64) (s pw : Loc) (E : apply.AEnv GF)
    (γr : ReadNames) (R : v3rpc.WSrv GF) (hmid : R.mid = mid) (hRE : R.E = E)
    (hoff : E.authMode = .off) (hk : kvCongr γr.kv γk) :
    isServerRead s E γr ∗ v3rpc.isWatchServer pw R ⊢
      watchSrvAtV γk mid R (etcdstart.srvWOf E γr false) := by
  iintro ⟨#Hrd, #Hw⟩
  ihave #Hinv := srvKVInvs_of_read s E γr $$ Hrd
  ihave #Hc : srvKVCoreM false E γr $$ []
  · rw [srvKVCoreM_false]; iexact Hinv
  iunfold v3rpc.isWatchServer at Hw
  icases Hw with ⟨-, -, -, -, -, -, -, -, -, #Hwso⟩
  iunfold v3rpc.watchSrvOk at Hwso
  icases Hwso with ⟨-, -, -, #Htag, -⟩
  have hks : kvSame γr.kv γk := by
    obtain ⟨h1, h2, h3, h4, -, -, h7, h8, h9, -, -, -⟩ := hk
    exact ⟨h1, h2, h3, h4, h8, h7, h9⟩
  unfold watchSrvAtV
  isplitr
  · ipureintro; exact ⟨hmid, by rw [hRE, hoff]⟩
  isplitr
  · rw [← hoff, ← hRE]; iexact Htag
  isplitr
  · simp only [etcdstart.srvWOf]
    iintro !> %L %Q #HL #Hau
    iunfold srvApi.histLb at HL
    icases HL with ⟨-, %L', %HL', #Hx, -⟩
    ihave %HNx := srvKVCoreM_Nx false E γr $$ Hc
    ihave Hx' : E.Nx L' $$ []
    · rw [HNx]; iexact Hx
    imod srvKVCoreM_fire false E γr γk hk.1.symm L' Q $$ Hc Hx' Hau with ⟨%C, %lt, -, #HQ, %HC⟩
    imodintro
    iexists C, lt
    iframe HQ
    ipureintro; exact HL'.1.trans HC
  isplitr
  · simp only [etcdstart.srvWOf]
    iintro !> %c Hc'
    iunfold srvApi.crevOk at Hc'
    icases Hc' with ⟨Hc', -⟩
    rw [← kvCmpPermit_same γr.kv γk hks]
    iexact Hc'
  simp only [etcdstart.srvWOf]
  iintro !> %L #H
  iintro !>
  iexact H

/-- The handler's response content (`watchDn`, at the server's TLS fact) is the entry's (`watchDnT` at `True`) at an
auth-off tag. -/
theorem watchDn_off (γs : StreamNames) (R : v3rpc.WSrv GF) (W : v3rpc.SrvW GF) (tok : Option GoString) (j : Nat)
    (m : v3rpc.WatchRespM) :
    auth.modeTag R.tag .off ⊢ v3rpc.watchDn γs R W tok j m -∗ v3rpc.watchDnT (fun _ => iprop(True)) γs R W tok j m := by
  rw [v3rpc.watchDn_eq]
  exact watchDnT_off _ _ γs R W tok j m

end member

end etcd_dist
end EtcdGrove
end Perennial
