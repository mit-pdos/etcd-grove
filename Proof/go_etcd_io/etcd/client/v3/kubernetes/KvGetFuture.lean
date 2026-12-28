/-
Lean-first (no Rocq counterpart).

**GAP-1's `kvGetFuture.law` from the generic `kv.Get`** (k8s-dist K8-51): `kv.Get.specG` at the view's
`Range` spec (`etcdRangeSpecV`, whose future-revision arm GAP-1 landed) with the caller's error outcome
`futureΨ` (the arm's content: a state below the revision asked, of the read's update), read back through the
retry interceptor's error outcome (`ifcErrOut`), which a client whose endpoints refuse no `Range`
(`kvWriteNR_range`) gets at the server's description. A defs-tier lemma over the spec; the linking module
applies it to the linked `kv.Get.specG` (`kvGetFuture_law_holds`, `EtcdClientDistLinked.lean`).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.kubernetes.KvDefs
public import Proof.go_etcd_io.etcd.client.v3.KVMembers

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace kubernetes

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver client

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **A range's future-revision error outcome** (persistent): for a request the server's check passes, the
future revision's description comes with a state of the read's update `Q` below the revision asked
(`etcdRangeSpecV`'s future arm). -/
def futureΨ (o : OpFull) (Q : KVState → IProp GF) (d : GoString) : IProp GF :=
  iprop(□ (⌜v3rpc.rangeCheck o = none⌝ -∗ ⌜d = go_etcd_io.etcd.cache.v3.futureRevDesc⌝ -∗
    ∃ σ : KVState, □ Q σ ∗ ⌜(σ.rev : Int) < sint.Z o.base.rev⌝) ∗
    □ (⌜v3rpc.rangeCheck o = none⌝ -∗ ⌜d = go_etcd_io.etcd.cache.v3.compactedDesc⌝ -∗
      ∃ (σ : KVState) (crev : Int), □ Q σ ∗
        ⌜crev ≤ (σ.rev : Int) ∧ sint.Z o.base.rev ≤ (σ.rev : Int) ∧
          sint.Z (mvcc.rangeRev (W64 (σ.rev : Int)) o.base.rev) < crev⌝))

instance futureΨ_persistent (o : OpFull) (Q : KVState → IProp GF) (d : GoString) :
    Persistent (futureΨ (GF := GF) o Q d) := by
  unfold futureΨ; infer_instance

/-- `rangePre_V` at the error outcome `futureΨ`. -/
theorem rangePre_VF (conn : Loc) (om : GrpcMd) (γ : KVNames) (o : OpFull) (Q : KVState → IProp GF) :
    rangeUpdK γ o Q ⊢ attemptPre (Req := pbRangeRequestU) (Rep := pbRangeResponse) conn om
      (etcdRangeSpecV γ) o (rangeStOk γ o Q) (futureΨ o Q) := by
  iintro Hu
  unfold attemptPre etcdRangeSpecV
  iintro %md -
  isplitr
  · iintro %hc
    imodintro
    iintro %d
    unfold futureΨ
    isplitl []
    · imodintro
      iintro %hc'
      exact absurd hc' hc
    · imodintro
      iintro %hc'
      exact absurd hc' hc
  isplitr
  · imodintro
    iintro %d %hd %hd2 -
    unfold futureΨ
    isplitl []
    · imodintro
      iintro - %hd'
      exact absurd hd' hd
    · imodintro
      iintro - %hd'
      exact absurd hd' hd2
  iexists Q
  isplitl [Hu]
  · iapply (rangeUpdK_V γ o Q) $$ Hu
  isplitr
  · isplit
    · iintro #H
      unfold futureΨ
      isplitl []
      · imodintro
        iintro - -
        iexact H
      · imodintro
        iintro - %hd'
        exact absurd hd' (Ne.symm compactedDesc_ne_futureRevDesc)
    · iintro #H
      unfold futureΨ
      isplitl []
      · imodintro
        iintro - %hd'
        exact absurd hd' compactedDesc_ne_futureRevDesc
      · imodintro
        iintro - -
        iexact H
  iintro %m Hm
  iapply (rangeStOkV_K γ o Q m) $$ Hm

/-- The server's check passes only a valid sort option. -/
theorem sortValid_of_rangeCheck (o : OpFull) (h : v3rpc.rangeCheck (rangeWireOf o) = none) :
    sortValid o = true := by
  unfold v3rpc.rangeCheck at h
  unfold sortValid
  cases hs : o.base.sortSet
  · simp
  · simp only [rangeWireOf, txn.rangeOpOf, sortOrderWire, sortTargetWire, hs, ↓reduceIte,
      v3rpc.sortOrderKnown, v3rpc.sortTargetKnown] at h ⊢
    split at h
    · simp at h
    split at h
    · simp at h
    split at h
    · simp at h
    rename_i h2 h3
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h2 h3
    replace h2 := Classical.byContradiction h2
    replace h3 := Classical.byContradiction h3
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq]
    obtain ⟨h2a, h2b⟩ := h2
    obtain ⟨h3a, h3b⟩ := h3
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> word

/-- **`kvGetFuture.law` from `kv.Get.specG`** (see the file header). -/
theorem kvGetFuture.law_of_specG (wp_GetG : kv.Get.specG (GF := GF) (hG := hG)) :
    kvGetFuture.law (GF := GF) (hG := hG) := by
  intro api γ ci cd key sl gs R Q
  iintro %Φ ⟨#Pc, Hlt, #Hkv, #Hctx, #Hce, Hopts, HR, #Hsn, %Hg, #Hu, %Hsz⟩ HΦ
  ihave #HctxO := ctxOk_outgoingC ci cd $$ Hctx
  iunfold metadata.outgoingCtxOkC at HctxO
  icases HctxO with ⟨%om, #Hom⟩
  iunfold isKv at Hkv
  icases Hkv with ⟨%addrs, #Hobj, #Hregs, #Hnr⟩
  icases (kvObjAt_conn api addrs).1 $$ Hobj with ⟨%conn, #Hobj⟩
  ihave #HnrR : noRefusalFor go!"/etcdserverpb.KV/Range" addrs $$ [Hnr]
  · iunfold kvDupNR at Hnr
    icases Hnr with (%h | #Hw)
    · exact absurd h (by simp)
    · iapply (kvWriteNR_range addrs) $$ Hw
  ihave #Hu' := readAu_upd γ (rangeWireOf (opGetModel key gs)) Q $$ Hu
  iapply (wp_GetG api conn addrs ci om cd key sl gs R (etcdRangeSpecV γ)
    (rangeStOk γ (rangeWireOf (opGetModel key gs)) Q) (futureΨ (rangeWireOf (opGetModel key gs)) Q))
    $$ [Hlt Hopts HR]
  · iframe #
    iframe Hlt Hopts HR
    isplitl []
    · ipureintro; exact Hg
    isplitl []
    · iapply (kvRegsV_rpcRange addrs γ) $$ Hregs
    isplitl []; rotate_left
    · ipureintro; exact Hsz
    imodintro
    inext
    iapply (rangePre_VF conn om γ (rangeWireOf (opGetModel key gs)) Q) $$ Hu'
  inext
  iintro %resp %err ⟨Hlt, Heo, HR, Hout⟩
  iapply HΦ
  iframe Hlt HR
  iunfold rangeCallOut at Hout
  icases Hout with (⟨%Herr, Hm⟩ | ⟨%Herr, #Hse, #Hcl⟩)
  · ileft
    isplitl []
    · ipureintro; exact Herr
    icases Hm with ⟨%m, Hm, Hq⟩
    iunfold rangeStOk at Hq
    icases Hq with ⟨%σ, HQ, %Hs⟩
    iexists m, σ
    iframe Hm HQ
    ipureintro; exact Hs
  obtain ⟨Hne, Hce', Hnull⟩ := Herr
  iright
  isplitl []
  · ipureintro; exact ⟨Hne, Hnull⟩
  isplitl []
  · unfold kvErr
    iframe #
    ipureintro; exact Hce'
  iintro %hc
  ihave Heo := Heo $$ %(⟨Hne, sortValid_of_rangeCheck _ hc.1⟩)
  unfold k8s.rangeErrSound
  icases Heo with (Heo | %Hctxe)
  · ihave Heo := ifcErrOutA_out $$ Heo
    iunfold ifcErrOut at Heo
    icases Heo with ⟨%d, #Hd, Heo⟩
    iexists d
    iframe Hd
    by_cases hm : d ∈ handlerDescs
    · ihave #Hψ := Heo $$ %kvMethod_range HnrR %hm
      unfold futureΨ
      icases Hψ with ⟨#Hψf, #Hψc⟩
      isplitl []
      · imodintro
        iintro %hd -
        ihave ⟨%σ, #HQ, %Hlt⟩ := Hψf $$ %hc.1 %hd
        iexists W64 0, σ
        iframe HQ
        ipureintro
        have e : sint.Z (rangeWireOf (opGetModel key gs)).base.rev =
            BitVec.toInt (rangeWireOf (opGetModel key gs)).base.rev := rfl
        simp only [sint.nat]
        omega
      · imodintro
        iintro %hd -
        ihave ⟨%σ, %crev, #HQ, %Hlt⟩ := Hψc $$ %hc.1 %hd
        iexists W64 0, σ, crev
        iframe HQ
        ipureintro; exact Hlt
    · isplitl []
      · imodintro
        iintro %hd
        exfalso; apply hm; rw [hd]; simp [handlerDescs]
      · imodintro
        iintro %hd
        exfalso; apply hm; rw [hd]; simp [handlerDescs]
  · ihave ⟨%d, #Hd⟩ := go_etcd_io.etcd.cache.v3.statusErrOk_descIs _ $$ Hse
    iexists d
    iframe Hd
    obtain ⟨e, he, hsh⟩ := Hctxe
    isplitl []
    · imodintro
      iintro - %hty
      exact absurd (hty e he hsh.2) hsh.1
    · imodintro
      iintro - %hty
      exact absurd (hty e he hsh.2) hsh.1

end defs

end kubernetes
end EtcdGrove
end Perennial
