/-
Proof of `Spec/go_etcd_io/etcd/client/v3/kv__Do.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.kv__Do
public import Spec.go_etcd_io.etcd.client.v3.Op__IsSortOptionValid
public import Spec.go_etcd_io.etcd.client.v3.Op__toRangeRequest
public import Spec.go_etcd_io.etcd.client.v3.retryKVClient__Range
public import Spec.go_etcd_io.etcd.client.v3.retryKVClient__Put
public import Spec.go_etcd_io.etcd.client.v3.retryKVClient__DeleteRange
public import Spec.go_etcd_io.etcd.client.v3.ContextError
public import Proof.go_etcd_io.etcd.client.v3.KVMembers

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 client

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- `kv.Do` for any specs registered at the connection (`doRunGen`): `doOut`. -/
theorem kv.Do.wp_generic
    (wp_IsSortOptionValid : Op.IsSortOptionValid.spec (GF := GF) (hG := hG))
    (wp_toRangeRequest : Op.toRangeRequest.spec (GF := GF) (hG := hG))
    (wp_retry_Range : retryKVClient.Range.spec (GF := GF) (hG := hG))
    (wp_retry_Put : retryKVClient.Put.spec (GF := GF) (hG := hG))
    (wp_retry_DeleteRange : retryKVClient.DeleteRange.spec (GF := GF) (hG := hG))
    (wp_ContextError : ContextError.spec (GF := GF) (hG := hG)) :
    kv.Do.specG (GF := GF) (hG := hG) := by
  intro api conn addr ci om cd opv o Sp Qp Sr Qr Sd Qd Ψr Ψp
  wp_start as ⟨Hlt, #Hkv, #Hom, #Hctx, #Hce, #Hat, Hrun, %Hsz⟩
  iunfold kvObjAtC at Hkv
  icases Hkv with ⟨%rkv, %sl, #Hremote, #Hrkv, #Hconn, #Hcopts, #Hco⟩
  iunfold callOptsAt at Hco
  icases Hco with ⟨%vs, #Hsl, %Hcap, #Hok, %Hsc⟩
  ihave Hat' := Hat
  iunfold opFullAt at Hat'
  icases Hat' with ⟨-, -, %Hf2, -, -⟩
  obtain ⟨ht, -⟩ := Hf2
  wp_auto
  rw [ht]
  iunfold doRunGen at Hrun
  icases Hrun with (⟨%Ht, #Hsn, #Hrpc, #Hrun⟩ | ⟨%Hp, #Hrpc, Hrun⟩ | ⟨%Hd, #Hrpc, Hrun⟩)
  · -- a range
    rw [Ht]
    wp_auto
    wp_method_call
    wp_call
    wp_auto
    wp_apply wp_IsSortOptionValid opv o $$ []
    · iframe #
    cases hsv : sortValid o
    · -- an invalid sort option: `rpctypes.ErrInvalidSortOption`
      have hss : o.base.sortSet = true := by
        cases h : o.base.sortSet
        · simp [sortValid, h] at hsv
        · rfl
      simp only [sortNamesIf, hss, ↓reduceIte]
      ihave #Hsn' := Hsn
      iunfold sortNamesOk at Hsn'
      icases Hsn' with ⟨⟨%e, #He, %Hev, #Hse, #Hcl⟩, -, -⟩
      wp_auto
      ihave ⟨%mC, #HmC⟩ := go_etcd_io.etcd.cache.v3.statusErrOk_descIs _ $$ Hse
      wp_apply wp_ContextError ci cd e mC $$ [$Hse $HmC] as %err' ⟨%Herr', #Hse', #Hclw, -⟩
      · iframe #; ipureintro; exact fun _ => Hev.2
      ihave #Hcl' := Hclw $$ Hcl
      iapply HΦ
      iframe Hlt
      isplitr
      · iright
        isplitl []
        · iintro %h; exact absurd h.2.2 (by simp [hsv])
        · iintro %h; first | exact absurd (h.1.symm.trans Ht) (by decide) | exact absurd h.1 (by decide)
      unfold doOut
      simp only [Ht, ↓reduceIte]
      isplitl []
      · ipureintro
        refine ⟨rfl, ?_, ?_, ?_⟩ <;>
          (first | exact .inr rfl | (left; assumption))
      unfold rangeCallOut
      iright
      iframe #
      ipureintro
      exact ⟨(Herr'.2 Hev.1).1, (Herr'.2 Hev.1).2, rfl⟩
    wp_auto
    try wp_method_call
    try wp_call
    wp_auto
    wp_apply wp_toRangeRequest opv o $$ [] as %r ⟨%req, Hr, #Hk, #He, %Hreq⟩
    · iframe #; ipureintro; exact Ht
    obtain ⟨Hreq, Hunk⟩ := Hreq
    ihave #Hrun' : □ ▷ attemptPre conn om Sr (rangeReqOp req o.key o.base.rangeEnd) Qr Ψr $$ []
    · rw [Hreq]; iexact Hrun
    wp_apply wp_retry_Range rkv conn addr Sr Qr ci om cd r req o.key o.base.rangeEnd sl vs Ψr $$ [Hlt Hr]
      as %resp %err ⟨Hlt, -, Hres, Heo⟩
    · iframe #
      iframe
      isplitl []
      · ipureintro; exact Hcap
      ipureintro; exact ⟨Hunk, Hsz.range_lt req⟩
    iunfold rangeCallOut at Hres
    icases Hres with (⟨%Herr, Hm⟩ | ⟨%Herr, #Hse, #Hcl⟩)
    · subst Herr
      wp_auto
      iapply HΦ
      iframe Hlt
      isplitr
      · iright
        isplitl []
        · iintro %h; exact absurd rfl h.2.1
        · iintro %h; exact absurd rfl h.2
      unfold doOut
      simp only [Ht, ↓reduceIte]
      isplitl []
      · ipureintro
        refine ⟨rfl, ?_, ?_, ?_⟩ <;>
          (first | exact .inr rfl | (left; assumption))
      unfold rangeCallOut
      ileft
      iframe Hm
      ipureintro; rfl
    · obtain ⟨Hne, Hce', Hnull⟩ := Herr
      cases err with
      | nil => exact absurd rfl Hne
      | ok ei =>
        wp_auto
        ihave Heo1 := Heo $$ %(by simp)
        iunfold ifcErrOut at Heo1
        icases Heo1 with ⟨%d, #Hd, Heo1⟩
        wp_apply wp_ContextError ci cd (GoInterface.ok ei) d $$ [$Hse $Hd] as %err' ⟨%Herr', #Hse', #Hclw, #Hd', -⟩
        · iframe #; ipureintro; exact fun _ => Hce'
        ihave #Hcl' := Hclw $$ Hcl
        iapply HΦ
        iframe Hlt
        isplitl [Heo1]
        · icases Hd' with (Hd' | #hctx)
          · icases Hd' with (%hd | #Hd2)
            · exact absurd hd (by simp)
            iright
            isplitl [Heo1]
            · iintro -
              iapply (ifcErrOut_intro _ _ _ _ d) $$ Hd2 Heo1
            · iintro %h; first | exact absurd (h.1.symm.trans Ht) (by decide) | exact absurd h.1 (by decide)
          · ileft; iexact hctx
        unfold doOut
        simp only [Ht, ↓reduceIte]
        isplitl []
        · ipureintro
          refine ⟨rfl, ?_, ?_, ?_⟩ <;>
          (first | exact .inr rfl | (left; assumption))
        unfold rangeCallOut
        iright
        iframe #
        ipureintro
        exact ⟨(Herr'.2 (by simp)).1, (Herr'.2 (by simp)).2, rfl⟩
  · -- a put
    rw [Hp]
    wp_auto
    ihave Hat' := Hat
    iunfold opFullAt at Hat'
    icases Hat' with ⟨Hat0, #Hkey, %Hf2, #Hval, -⟩
    iunfold opAt at Hat0
    icases Hat0 with ⟨%Hf, -⟩
    unfold OpFields at Hf
    obtain ⟨-, hpk, -⟩ := Hf
    obtain ⟨-, -, -, -, hlease, hiv, hil, -⟩ := Hf2
    ihave Hrun' : reqPre conn go!"/etcdserverpb.KV/Put" addr vs (attemptPre conn om Sp (putReqOp
        { state' := zeroValDef, Key' := opv.key', Value' := opv.val', Lease' := opv.leaseID',
          PrevKv' := opv.prevKV', IgnoreValue' := opv.ignoreValue',
          IgnoreLease' := opv.ignoreLease', unknownFields' := slice.nil, sizeCache' := 0 }
        o.key o.val) Qp Ψp) $$ [Hrun]
    · simp only [putReqOp, putWireOf, hlease, hpk, hiv, hil]
      iapply kvReqPre_conn api rkv conn go!"/etcdserverpb.KV/Put" (.inl rfl) addr vs _ Hsc $$ [Hrun]
      iframe Hremote Hrkv Hrun
    wp_apply wp_retry_Put rkv conn addr Sp Qp ci om cd _ _ o.key o.val sl vs Ψp $$ [Hlt «$r0» Hrun']
      as %resp %err ⟨Hlt, -, Hres, Heo⟩
    · iframe #
      iframe
      try (simp only []; iframe #)
      try (ipureintro; exact ⟨trivial, Hsz.put_lt _⟩)
    iunfold putCallOut at Hres
    icases Hres with (⟨%Herr, Hm⟩ | ⟨%Herr, #Hse, #Hcl⟩)
    · subst Herr
      wp_auto
      iapply HΦ
      iframe Hlt
      isplitr
      · iright
        isplitl []
        · iintro %h; exfalso
          first | exact absurd (h.1.symm.trans Hp) (by decide) | exact absurd (h.1.symm.trans Hp.1) (by decide) | exact absurd h.1 (by decide)
        · iintro %h; exact absurd rfl h.2
      unfold doOut
      rw [Hp]; simp only [show (W64 2 = W64 1) = False by decide, ↓reduceIte]
      isplitl []
      · ipureintro
        refine ⟨rfl, ?_, ?_, ?_⟩ <;>
          (first | exact .inr rfl | (left; assumption))
      unfold putCallOut
      ileft
      iframe Hm
      ipureintro; rfl
    · obtain ⟨Hne, Hce', Hnull⟩ := Herr
      cases err with
      | nil => exact absurd rfl Hne
      | ok ei =>
        wp_auto
        ihave Heo1 := Heo $$ %(by simp)
        iunfold ifcErrOut at Heo1
        icases Heo1 with ⟨%d, #Hd, Heo1⟩
        wp_apply wp_ContextError ci cd (GoInterface.ok ei) d $$ [$Hse $Hd] as %err' ⟨%Herr', #Hse', #Hclw, #Hd', -⟩
        · iframe #; ipureintro; exact fun _ => Hce'
        ihave #Hcl' := Hclw $$ Hcl
        iapply HΦ
        iframe Hlt
        isplitl [Heo1]
        · icases Hd' with (Hd' | #hctx)
          · icases Hd' with (%hd | #Hd2)
            · exact absurd hd (by simp)
            iright
            isplitl []
            · iintro %h; exfalso
              first | exact absurd (h.1.symm.trans Hp) (by decide) | exact absurd (h.1.symm.trans Hp.1) (by decide) | exact absurd h.1 (by decide)
            · iintro -
              iapply (ifcErrOut_intro _ _ _ _ d) $$ Hd2 Heo1
          · ileft; iexact hctx
        unfold doOut
        rw [Hp]; simp only [show (W64 2 = W64 1) = False by decide, ↓reduceIte]
        isplitl []
        · ipureintro
          refine ⟨rfl, ?_, ?_, ?_⟩ <;>
          (first | exact .inr rfl | (left; assumption))
        unfold putCallOut
        iright
        iframe #
        ipureintro
        exact ⟨(Herr'.2 (by simp)).1, (Herr'.2 (by simp)).2, rfl⟩

  · -- a delete
    rw [Hd]
    wp_auto
    ihave Hat' := Hat
    iunfold opFullAt at Hat'
    icases Hat' with ⟨Hat0, #Hkey, -, -, -⟩
    iunfold opAt at Hat0
    icases Hat0 with ⟨%Hf, #Hend⟩
    unfold OpFields at Hf
    obtain ⟨-, hpk, -⟩ := Hf
    ihave Hrun' : reqPre conn go!"/etcdserverpb.KV/DeleteRange" addr vs (attemptPre conn om Sd (deleteReqOp
        { state' := zeroValDef, Key' := opv.key', RangeEnd' := opv.end', PrevKv' := opv.prevKV',
          unknownFields' := slice.nil, sizeCache' := 0 }
        o.key o.base.rangeEnd) Qd) $$ [Hrun]
    · simp only [deleteReqOp, deleteWireOf, hpk]
      iapply kvReqPre_conn api rkv conn go!"/etcdserverpb.KV/DeleteRange" (.inr (.inl rfl)) addr vs _ Hsc $$ [Hrun]
      iframe Hremote Hrkv Hrun
    wp_apply wp_retry_DeleteRange rkv conn addr Sd Qd ci om cd _ _ o.key o.base.rangeEnd sl vs
      $$ [Hlt «$r0» Hrun'] as %resp %err ⟨Hlt, -, Hres⟩
    · iframe #
      iframe
      try (simp only []; iframe #)
      try (ipureintro; exact ⟨trivial, Hsz.delete_lt _⟩)
    iunfold deleteCallOut at Hres
    icases Hres with (⟨%Herr, Hm⟩ | ⟨%Herr, #Hse, #Hcl⟩)
    · subst Herr
      wp_auto
      iapply HΦ
      iframe Hlt
      isplitr
      · iright
        isplitl []
        · iintro %h; exfalso
          first | exact absurd (h.1.symm.trans Hd) (by decide) | exact absurd (h.1.symm.trans Hd.1) (by decide) | exact absurd h.1 (by decide)
        · iintro %h; first | exact absurd (h.1.symm.trans Hd) (by decide) | exact absurd h.1 (by decide)
      unfold doOut
      rw [Hd]; simp only [show (W64 3 = W64 1) = False by decide,
        show (W64 3 = W64 2) = False by decide, ↓reduceIte]
      isplitl []
      · ipureintro
        refine ⟨rfl, ?_, ?_, ?_⟩ <;>
          (first | exact .inr rfl | (left; exact ⟨fun h => absurd (h.symm.trans Hd) (by decide), fun h => absurd (h.symm.trans Hd) (by decide)⟩))
      unfold deleteCallOut
      ileft
      iframe Hm
      ipureintro; rfl
    · obtain ⟨Hne, Hce', Hnull⟩ := Herr
      cases err with
      | nil => exact absurd rfl Hne
      | ok ei =>
        wp_auto
        ihave ⟨%mC, #HmC⟩ := go_etcd_io.etcd.cache.v3.statusErrOk_descIs _ $$ Hse
        wp_apply wp_ContextError ci cd (GoInterface.ok ei) mC $$ [$Hse $HmC] as %err' ⟨%Herr', #Hse', #Hclw, -⟩
        · iframe #; ipureintro; exact fun _ => Hce'
        ihave #Hcl' := Hclw $$ Hcl
        iapply HΦ
        iframe Hlt
        isplitr
        · iright
          isplitl []
          · iintro %h; exfalso
            first | exact absurd (h.1.symm.trans Hd) (by decide) | exact absurd (h.1.symm.trans Hd.1) (by decide) | exact absurd h.1 (by decide)
          · iintro %h; first | exact absurd (h.1.symm.trans Hd) (by decide) | exact absurd h.1 (by decide)
        unfold doOut
        rw [Hd]; simp only [show (W64 3 = W64 1) = False by decide,
          show (W64 3 = W64 2) = False by decide, ↓reduceIte]
        isplitl []
        · ipureintro
          refine ⟨rfl, ?_, ?_, ?_⟩ <;>
          (first | exact .inr rfl | (left; exact ⟨fun h => absurd (h.symm.trans Hd) (by decide), fun h => absurd (h.symm.trans Hd) (by decide)⟩))
        unfold deleteCallOut
        iright
        iframe #
        ipureintro
        exact ⟨(Herr'.2 (by simp)).1, (Herr'.2 (by simp)).2, rfl⟩

/-- `kv.Do` on a `*kv` of the members (D44): `kv.Do.wp_generic` at the members' specs, registered
by `isKV`'s registrations (`kvRegs_rpcRange`, ...) and met by the caller's side (`rangeSpec_of`,
...). -/
theorem kv.Do.wp_members
    (wp_IsSortOptionValid : Op.IsSortOptionValid.spec (GF := GF) (hG := hG))
    (wp_toRangeRequest : Op.toRangeRequest.spec (GF := GF) (hG := hG))
    (wp_retry_Range : retryKVClient.Range.spec (GF := GF) (hG := hG))
    (wp_retry_Put : retryKVClient.Put.spec (GF := GF) (hG := hG))
    (wp_retry_DeleteRange : retryKVClient.DeleteRange.spec (GF := GF) (hG := hG))
    (wp_ContextError : ContextError.spec (GF := GF) (hG := hG)) :
    kv.Do.specM (GF := GF) (hG := hG) := by
  intro api ms ci cd opv o c F Q
  iintro %Φ ⟨#Pc, Hlt, #Hkv, #Hctx, #Hce, Hat, Hrun, %Hsz⟩ HΦ
  ihave #HctxO := ctxOk_outgoingC ci cd $$ Hctx
  iunfold metadata.outgoingCtxOkC at HctxO
  icases HctxO with ⟨%om, #Hom⟩
  iunfold isKV at Hkv
  icases Hkv with ⟨#Hobj, #Hregs⟩
  icases (kvObjAt_conn api (ms.map SrvAt.addr)).1 $$ Hobj with ⟨%conn, #Hobj⟩
  -- the plain specs at every metadata (`GrpcSpec.md`)
  iapply (kv.Do.wp_generic wp_IsSortOptionValid wp_toRangeRequest wp_retry_Range wp_retry_Put
    wp_retry_DeleteRange wp_ContextError api conn (ms.map SrvAt.addr) ci om cd opv o
    (GrpcSpec.md (kvPutSpec ms)) (putAns ms F (putWireOf o) Q)
    (GrpcSpec.md (kvRangeSpec ms)) (rangeAns ms c F (rangeWireOf o) Q)
    (GrpcSpec.md (kvDeleteSpec ms)) (delAns ms F (deleteWireOf o) Q) (fun _ => iprop(True))
    (fun _ => iprop(True))) $$ [Hlt Hat Hrun]
  · iframe #
    iframe Hlt Hat
    isplitl [Hrun]; rotate_left
    · ipureintro; exact Hsz
    iunfold doRunM at Hrun
    unfold doRunGen
    icases Hrun with (⟨%Ht, #Hsn, #Hk, #Hu⟩ | ⟨%Hp, #HF, Hu⟩ | ⟨%Hd, #HF, Hu⟩)
    · ileft
      isplitl []
      · ipureintro; exact Ht
      iframe Hsn
      isplitl []
      · iapply (isGrpcRpcs_md _ _ _).1; iapply (kvRegs_rpcRange ms) $$ Hregs
      imodintro
      inext
      iapply (attemptPre_md conn om (kvRangeSpec ms) (rangeWireOf o)
        (rangeAns ms c F (rangeWireOf o) Q))
      iapply (rangeSpec_of ms c F (rangeWireOf o) Q)
      iframe Hk Hu
    · iright
      ileft
      isplitl []
      · ipureintro; exact Hp.1
      isplitl []
      · iapply (isGrpcRpcs_md _ _ _).1; iapply (kvRegs_rpcPut ms) $$ Hregs
      iapply (kvReqPre_wand api (ms.map SrvAt.addr) (floorsAt ms F) _ _
        ((putSpec_of ms F (putWireOf o) Q Hp.2).trans
          (attemptPre_md conn om (kvPutSpec ms) _ _)))
      iframe HF Hu
    · iright
      iright
      isplitl []
      · ipureintro; exact Hd
      isplitl []
      · iapply (isGrpcRpcs_md _ _ _).1; iapply (kvRegs_rpcDelete ms) $$ Hregs
      iapply (kvReqPre_wand api (ms.map SrvAt.addr) (floorsAt ms F) _ _
        ((deleteSpec_of ms F (deleteWireOf o) Q).trans
          (attemptPre_md conn om (kvDeleteSpec ms) _ _)))
      iframe HF Hu
  inext
  iintro %r %err ⟨Hlt, -, Hout⟩
  iapply HΦ $$ [Hlt Hout]
  iframe Hlt Hout

/-- `kv.Do` on a `*kv` of etcd's KV `γ` (D44; stage A, 2026-11-27): `kv.Do.wp_generic` at the
view specs its endpoints register (`isKv`, `kvRegsV_rpcRange`, ...), met by the caller's update at
`γ` (`rangePre_V`, `putPre_V`, `delPre_V`); the reply facts are the specs' (`putStOk`, ...). -/
theorem kv.Do.wp_proof
    (wp_IsSortOptionValid : Op.IsSortOptionValid.spec (GF := GF) (hG := hG))
    (wp_toRangeRequest : Op.toRangeRequest.spec (GF := GF) (hG := hG))
    (wp_retry_Range : retryKVClient.Range.spec (GF := GF) (hG := hG))
    (wp_retry_Put : retryKVClient.Put.spec (GF := GF) (hG := hG))
    (wp_retry_DeleteRange : retryKVClient.DeleteRange.spec (GF := GF) (hG := hG))
    (wp_ContextError : ContextError.spec (GF := GF) (hG := hG)) :
    kv.Do.spec (GF := GF) (hG := hG) := by
  intro api γ wl dup ci cd opv o Q
  iintro %Φ ⟨#Pc, Hlt, #Hkv, #Hctx, #Hce, Hat, Hrun, %Hsz⟩ HΦ
  ihave #HctxO := ctxOk_outgoingC ci cd $$ Hctx
  iunfold metadata.outgoingCtxOkC at HctxO
  icases HctxO with ⟨%om, #Hom⟩
  iunfold isKvW at Hkv
  icases Hkv with ⟨%addrs, #Hobj, #Hregs, #Hnr⟩
  icases (kvObjAt_conn api addrs).1 $$ Hobj with ⟨%conn, #Hobj⟩
  iapply (kv.Do.wp_generic wp_IsSortOptionValid wp_toRangeRequest wp_retry_Range wp_retry_Put
    wp_retry_DeleteRange wp_ContextError api conn addrs ci om cd opv o
    (etcdPutSpecVW γ wl) (putStOk γ (putWireOf o) Q)
    (etcdRangeSpecV γ) (rangeStOk (rangeWireOf o) Q)
    (etcdDeleteSpecVW γ wl) (delStOk (deleteWireOf o) Q) (fun _ => iprop(True))
    (putErrV (putWireOf o) Q)) $$ [Hlt Hat Hrun]
  · iframe #
    iframe Hlt Hat
    isplitl [Hrun]; rotate_left
    · ipureintro; exact Hsz
    iunfold doRunOk at Hrun
    unfold doRunGen
    icases Hrun with (⟨%Ht, #Hsn, #Hu⟩ | ⟨%Hp, Hu⟩ | ⟨%Hd, Hu⟩)
    · ileft
      isplitl []
      · ipureintro; exact Ht
      iframe Hsn
      isplitl []
      · iapply (kvRegsVW_rpcRange addrs γ wl) $$ Hregs
      ihave #Hu := readAu_upd γ (rangeWireOf o) Q $$ Hu
      imodintro
      inext
      iapply (rangePre_V conn om γ (rangeWireOf o) Q) $$ Hu
    · iright
      ileft
      isplitl []
      · ipureintro; exact Hp.1
      isplitl []
      · iapply (kvRegsVW_rpcPut addrs γ wl) $$ Hregs
      ihave Hu := writeAu_upd dup γ _ Q $$ Hu
      iapply (kvReqPre_of_upd api addrs dup _ _
        (putPre_VW conn om γ wl (putWireOf o) Q Hp.2.1 Hp.2.2))
      isplitl []
      · iexact Hnr
      · iexact Hu
    · iright
      iright
      isplitl []
      · ipureintro; exact Hd.1
      isplitl []
      · iapply (kvRegsVW_rpcDelete addrs γ wl) $$ Hregs
      ihave Hu := writeAu_upd dup γ _ Q $$ Hu
      iapply (kvReqPre_of_upd api addrs dup _ _
        (delPre_VW conn om γ wl (deleteWireOf o) Q Hd.2))
      isplitl []
      · iexact Hnr
      · iexact Hu
  inext
  iintro %r %err ⟨Hlt, Heo, Hout⟩
  iapply HΦ
  iframe Hlt Hout
  -- (kvscw, #84) a failed put's description, at key-not-found's the update fired at a refused state
  icases Heo with (#Hc | ⟨-, Hp⟩)
  · ileft; iexact Hc
  iright
  iintro %h
  obtain ⟨ht, hdup, hne⟩ := h
  subst hdup
  ihave Hp := Hp $$ %(⟨ht, hne⟩)
  iunfold ifcErrOut at Hp
  icases Hp with ⟨%d, #Hd, Hp⟩
  iexists d
  iframe Hd
  ihave #Hnr' := kvDupNR_noRefusal addrs go!"/etcdserverpb.KV/Put" (.inl rfl) $$ Hnr
  by_cases hdh : d ∈ handlerDescs
  · ihave H := Hp $$ %kvMethod_put Hnr' %hdh
    iunfold putErrV at H
    iexact H
  · isplitr
    · ipureintro
      constructor <;> (intro he; subst he)
      · exact hdh dupKeyDesc_mem_handlerDescs
      · exact hdh tooManyOpsDesc_mem_handlerDescs
    iintro %hd
    subst hd
    exact absurd keyNotFoundDesc_mem_handlerDescs hdh

end proof

end EtcdGrove
end Perennial
