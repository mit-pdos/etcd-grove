/-
**A client of etcd's KV answers `Get`, and `Do` of a get, under any prefix** (#102 item 14). Lean-first (no Rocq
counterpart).

`isEtcdGetKV_of_reads`, `isEtcdDoKV_of_reads`: a `*kv` of etcd's KV `γ.kv` (`isKv`) meets the two get contracts at the
adapter's model, from what reading needs (`kmReads`). The prefix may be `[]`: `kvGetAnswer` says nothing of the keys that
the get did not select, so no cell for every key is needed (`kv_get_reads`' `kvGetResultC` has them, for a non-empty
prefix).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.KMGet
public import Proof.go_etcd_io.etcd.client.v3.KVDoPlain
public import Proof.go_etcd_io.etcd.cache.v3.InvEtcdTxnOwn

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace client

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver

section proofs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- **A linearizable exact get's reply answers it**: its state `σ` is one the client saw after the changes `l0`. -/
theorem kvGetAnswer_of_range (γ : KMNames) (pfx : GoString) (lo : w64) (l0 : List (List mvcc.Change)) (o : OpFull)
    (hs : o.getServed) (hll : sint.Z lo ≤ l0.length) (resp : Loc) (m : RangeRespM) :
    rangeRespMsg resp m ∗ rangeStOk γ.kv (rangeWireOf o) (kmSeenQ γ l0) m ⊢
      kvGetAnswer (EM := etcdModelOfKV γ) (GF := GF) pfx lo o resp GoInterface.nil := by
  iintro ⟨#Hm, Hst⟩
  have hws : (rangeWireOf o).base.serializable = false := by
    rw [(wire_fields _).2.2.2.2.2.2.1]; exact hs.2
  unfold rangeStOk
  simp only [hws, Bool.false_eq_true, ↓reduceIte]
  icases Hst with ⟨%σ, #HQ, %Hs⟩
  iunfold kmSeenQ at HQ
  icases HQ with ⟨#Hlb, %Hpre⟩
  obtain ⟨-, hsrv, -, hrev, h3, hok⟩ := Hs
  replace h3 := h3.lt
  have hrc := kvLogOk_rev σ hok
  have hkvs := kvLogOk_kvs σ hok
  have hfl : sint.Z lo ≤ (σ.rev : Int) := by have := Hpre.length_le; omega
  ihave ⟨#Hreach, #Hra⟩ := km_reached_of γ σ.changes σ.rev (by omega) (by omega) $$ Hlb
  ihave ⟨#Hst, %Hwf⟩ := km_etcdState_last γ σ pfx hok $$ Hlb
  iunfold rangeRespMsg at Hm
  icases Hm with ⟨%Hrn, %h, %ksl, %ps, #Hh, #Hhf, #Hksl, #Hps, #Hkvs, #Hmore, -⟩
  iunfold hdrFull at Hhf
  icases Hhf with ⟨%Hhn, -, -, #Hrev, -, -⟩
  rw [hrev]
  unfold kvGetAnswer
  iright
  isplitl []
  · ipureintro; rfl
  iexists (W64 (σ.rev : Int))
  isplitl []
  · unfold getRespRev
    iexists h
    iframe #
    ipureintro; exact Hhn
  iframe Hreach
  isplitl []
  · rw [etcdModelOfKV_etcdReadAt]; iexact Hra
  isplitl []
  · ipureintro
    have : sint.Z (W64 (σ.rev : Int)) = σ.rev := by word
    refine ⟨fun _ => by rw [this]; exact hfl, by omega⟩
  unfold getRespRange
  split
  · rename_i hc
    have ha := wire_answer o hs.1 _ _ _ hsrv
    have hst : (σ.at (σ.readRev (rangeWireOf o).base.rev)).kvs = mvcc.stateAfter σ.log := by
      rw [(wire_fields _).2.2.1, hc.1]
      simp only [KVState.readRev, show sint.Z (W64 0) = 0 from rfl, Int.le_refl, ↓reduceIte]
      exact hkvs
    rw [hst] at ha
    ihave #Hpk := kvPtrsAt_of_kvsIs ps m.kvs $$ Hkvs
    iexists (txn.underPfx pfx (mvcc.stateAfter σ.log)), ksl, ps, m.kvs
    rw [etcdModelOfKV_etcdState]
    iframe #
    ipureintro
    refine ⟨Hwf, ?_⟩
    rw [v3rpc.rangeSel_underPfx pfx _ o hc.2]
    exact ha.1
  · itrivial

/-- **`kv.Get`** (see the file header). -/
theorem isEtcdGetKV_of_reads [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (api : Loc)
    (γ : KMNames) (dup : Bool) (pfx : GoString) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ isKv api γ.kv dup ∗ kmReads γ ∗ sortNamesOk ∗
        ctxErrClientAll ⊢
      isEtcdGetKV (EM := etcdModelOfKV γ) (kvIfaceOf api) pfx := by
  iintro ⟨#Pc, #Hkv, #Hinv, #Hsn, #Hall⟩
  unfold isEtcdGetKV
  iintro !> %ctx %cs %key %sl %gs %lo %Φ !> ⟨Hlt, #Hctx, #HctxO, #Hopts, #Hlo, %Hpre⟩ HΦ
  obtain ⟨Hnp, Ht, Hs, Hsz⟩ := Hpre
  ihave #Hsi := sortNamesIf_of_ok (opGetModel key gs).base.sortSet $$ Hsn
  iunfold ctxErrClientAll at Hall
  ihave #Hce := Hall $$ %ctx %cs Hctx
  ihave #Hok := ctxOk_of_isContext ctx cs $$ [$Hctx $HctxO]
  ihave #Hor := optsAt_res sl gs iprop(True) $$ Hopts
  imod km_reached_lb γ lo $$ Hlo with ⟨%l0, #Hl0, %Hll⟩
  ihave #Hau := kmReads_seen γ l0 $$ [$Hinv $Hl0]
  have hws : (rangeWireOf (opGetModel key gs)).base.serializable = false := by
    rw [(wire_fields _).2.2.2.2.2.2.1]; exact Hs.2
  iapply (v3.kv.wp_Get api γ.kv dup ctx cs key sl gs iprop(True) (kmSeenQ γ l0)) $$ [Hlt]
  · iframe #
    iframe Hlt
    isplitl []
    · ipureintro; exact ⟨Hnp, Ht⟩
    isplitl []; rotate_left
    · ipureintro; exact Hsz
    imodintro
    iright
    isplitl []
    · ipureintro; exact hws
    iunfold kvReadAu at Hau
    iunfold kvAu at Hau
    iexact Hau
  inext
  iintro %resp %err ⟨Hlt, -, Hout⟩
  iapply HΦ
  iframe Hlt
  icases Hout with (⟨%Herr, %m, %σ, #Hm, HQ, %Hst⟩ | ⟨%Herr, -⟩)
  · subst Herr
    iapply kvGetAnswer_of_range γ pfx lo l0 _ Hs Hll resp m
    iframe Hm
    unfold rangeStOk
    iexists σ
    iframe HQ
    ipureintro; exact Hst
  · unfold kvGetAnswer
    ileft; ipureintro; exact Herr.1

/-- **`kv.Do` of a get** (see the file header). -/
theorem isEtcdDoKV_of_reads [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (api : Loc)
    (γ : KMNames) (dup : Bool) (pfx : GoString) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ isKv api γ.kv dup ∗ kmReads γ ∗ sortNamesOk ∗
        ctxErrClientAll ⊢
      isEtcdDoKV (EM := etcdModelOfKV γ) (kvIfaceOf api) pfx := by
  iintro ⟨#Pc, #Hkv, #Hinv, #Hsn, #Hall⟩
  ihave #HkvW := isKv_W api γ.kv none dup $$ Hkv
  unfold isEtcdDoKV
  iintro !> %ctx %cs %opv %o %lo %Φ !> ⟨Hlt, #Hctx, #HctxO, #Hop, #Hlo, %Hpre⟩ HΦ
  obtain ⟨Ht, Hs, Hsz⟩ := Hpre
  ihave #Hsi := sortNamesIf_of_ok o.base.sortSet $$ Hsn
  iunfold ctxErrClientAll at Hall
  ihave #Hce := Hall $$ %ctx %cs Hctx
  ihave #Hok := ctxOk_of_isContext ctx cs $$ [$Hctx $HctxO]
  imod km_reached_lb γ lo $$ Hlo with ⟨%l0, #Hl0, %Hll⟩
  ihave #Hau := kmReads_seen γ l0 $$ [$Hinv $Hl0]
  have hws : (rangeWireOf o).base.serializable = false := by
    rw [(wire_fields _).2.2.2.2.2.2.1]; exact Hs.2
  iapply wp_fupd
  iapply (kv.Do.specP_of v3.kv.wp_Do api γ.kv none dup ctx cs opv o (kmSeenQ γ l0)) $$ [Hlt]
  · iframe #
    iframe Hlt
    isplitl []; rotate_left
    · ipureintro; exact Hsz
    unfold doRunOk
    ileft
    isplitl []
    · ipureintro; exact Ht
    iframe Hsi
    imodintro
    iright
    isplitl []
    · ipureintro; exact hws
    iunfold kvReadAu at Hau
    iunfold kvAu at Hau
    iexact Hau
  inext
  iintro %r %err ⟨Hlt, -, Hout⟩
  ihave Hg := doOut_get Ht $$ Hout
  imod rangeCallOut_persist _ _ _ $$ Hg with Hg
  imodintro
  iapply HΦ
  iframe Hlt
  iunfold rangeCallOutP at Hg
  icases Hg with (⟨%Herr, %m, #Hm, Hst⟩ | ⟨%Herr, -⟩)
  · subst Herr
    iapply kvGetAnswer_of_range γ pfx lo l0 _ Hs Hll r.get' m
    iframe Hm Hst
  · unfold kvGetAnswer
    ileft; ipureintro; exact Herr.1

end proofs

end client
end EtcdGrove
end Perennial
