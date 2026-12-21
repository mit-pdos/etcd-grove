/-
Proof of the spec of the same name. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.checkRangeStreamRequest
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.checkRangeRequest
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.txn.IsDefaultOrdering
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.txn.HasRevisionFilters
public import Spec.google_golang_org.grpc.status.Errorf

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.api
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

omit [GooseExts] in
/-- An `int32` enumeration value widened as `rangeOpOf` does is `c` iff the value is `c`. -/
theorem v3rpc.w64_of_w32_eq (x : w32) (c : Int) (hc0 : 0 ≤ c) (hc : c < 2 ^ 31) :
    (W64 (sint.Z x) : w64) = W64 c ↔ x = W32 c := by
  constructor
  · intro h
    have h1 : sint.Z (W64 (sint.Z x) : w64) = sint.Z (W64 c : w64) := by rw [h]
    have h2 : sint.Z (W64 (sint.Z x) : w64) = sint.Z x := by word
    have h3 : sint.Z (W64 c : w64) = c := by word
    rw [h2, h3] at h1
    word
  · intro h; subst h; word

theorem v3rpc.checkRangeStreamRequest.wp_proof
    (hRange : v3rpc.checkRangeRequest.spec (GF := GF) (hG := hG))
    (hDef : txn.IsDefaultOrdering.spec (GF := GF) (hG := hG))
    (hRev : txn.HasRevisionFilters.spec (GF := GF) (hG := hG))
    (hErrf : status.Errorf.spec (GF := GF) (hG := hG)) :
    v3rpc.checkRangeStreamRequest.spec (GF := GF) (hG := hG) := by
  intro r dq o
  wp_start as Hr
  ihave #Ptxn : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.txn $$ []
  · iPkgInit
  ihave #Pst : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.status $$ []
  · iPkgInit
  wp_auto
  wp_apply (hRange r dq o) $$ [$Hr] as %err ⟨Herr, Hr⟩
  -- (auth-mediation M3) the sort fields, read-only in the request at `dq`
  iunfold txn.rangeRequestAt at Hr
  icases Hr with ⟨%Hrn, %ksl, %esl, %k, %e, %rev, %limit, %order, %target, %ser, %ko, %co,
    %minM, %maxM, %minC, %maxC, Hk, #Hks, #He, #Hes, Hlim, Hrev, #Ho, #Ht, #Hser, #Hko, #Hco, #HminM,
    #HmaxM, #HminC, #HmaxC, %Hop, %Hkb, %Hend⟩
  ihave Hr : txn.rangeRequestAt r dq o $$ [Hk Hlim Hrev]
  · iunfold txn.rangeRequestAt
    isplitr
    · ipureintro; exact Hrn
    iexists ksl, esl, k, e, rev, limit, order, target, ser, ko, co, minM, maxM, minC, maxC
    iframe Hk Hlim Hrev
    iframe #
    ipureintro; exact ⟨Hop, Hkb, Hend⟩
  cases hc : v3rpc.rangeCheck o with
  | some ce =>
    simp only [v3rpc.checkRes]
    icases Herr with #Herr
    ihave He := Herr
    iunfold txn.errVarIs at He
    icases He with ⟨%ee, -, %Hee⟩
    subst Hee
    wp_auto
    iapply HΦ
    iframe Hr
    iexact Herr
  | none =>
    simp only [v3rpc.checkRes]
    icases Herr with %Hee
    subst Hee
    wp_auto
    wp_apply (hDef target order)
    have hord : (o.sortOrder = W64 0 ∨ (o.sortTarget = W64 0 ∧ o.sortOrder = W64 1)) ↔
        (order = W32 0 ∨ (target = W32 0 ∧ order = W32 1)) := by
      subst Hop
      simp only [txn.rangeOpOf]
      rw [v3rpc.w64_of_w32_eq order 0 (by decide) (by decide), v3rpc.w64_of_w32_eq target 0 (by decide) (by decide),
        v3rpc.w64_of_w32_eq order 1 (by decide) (by decide)]
    wp_if_destruct
    rotate_left
    · wp_apply (hErrf (W32 12)) as %e2 ⟨%He2, #Hse2, -⟩
      · ipureintro
        simp only [google_golang_org.grpc.codes.OK]
        exact ⟨fun h => absurd (go.intoVal_inj h) (by decide), by decide⟩
      iapply HΦ
      iframe Hr
      isplitr
      · ipureintro
        constructor
        · intro h; exact absurd h He2
        · intro h; exact absurd (hord.1 h.1) (by simpa using Hif)
      iapply go_etcd_io.etcd.cache.v3.srvErrOk_of_statusErrOk $$ Hse2
    have hdef : order = W32 0 ∨ (target = W32 0 ∧ order = W32 1) := by simpa using Hif
    wp_apply (hRev r dq o) $$ [$Hr] as Hr
    cases hrf : txn.hasRevFilters o
    rotate_left
    · wp_auto
      wp_apply (hErrf (W32 12)) as %e2 ⟨%He2, #Hse2, -⟩
      · ipureintro
        simp only [google_golang_org.grpc.codes.OK]
        exact ⟨fun h => absurd (go.intoVal_inj h) (by decide), by decide⟩
      iapply HΦ
      iframe Hr
      isplitr
      · ipureintro
        constructor
        · intro h; exact absurd h He2
        · intro h; rw [h.2] at hrf; exact absurd hrf (by decide)
      iapply go_etcd_io.etcd.cache.v3.srvErrOk_of_statusErrOk $$ Hse2
    · wp_auto
      iapply HΦ
      iframe Hr
      isplitr
      · ipureintro
        constructor
        · intro _; exact ⟨hord.2 hdef, hrf⟩
        · intro _; rfl
      iapply go_etcd_io.etcd.cache.v3.srvErrOk_nil

end proof

end EtcdGrove
end Perennial
