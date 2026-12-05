/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/WatchRequest__PbModelUnmarshal.lean`: the reset,
then `PbModelDecode` at depth 10000 from the empty message; its content's unknown fields are valid
(`watchReqDecodeC_valid`), so the decoded message, its cancel or progress member frozen (`watchReqDecSt_dec`), is the
decoded one (`watchReqDecC`).
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.WatchRequest__PbModelUnmarshal
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.WatchRequest__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbWatchRequest

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.api.v3 EtcdPb

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

set_option goose.wp.extras true

theorem WatchRequest.PbModelUnmarshal.wp_proof
    (wp_Decode : WatchRequest.PbModelDecode.spec (GF := GF) (hG := hG)) :
    WatchRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG) := by
  intro l b dq bs
  wp_start as ⟨Hl, Hb⟩
  iunfold watchReqAny at Hl
  icases Hl with ⟨%v, Hl⟩
  ihave %Hlen0 := ownSlice_len _ _ _ $$ Hb
  wp_auto
  ihave Hst := watchReqDecSt_zero l $$ Hl
  wp_apply (wp_Decode l watchReqEmpty b dq bs (W64 10000)
    (by simp only [watchReqFLen, WatchReqC.createOr, watchReqEmpty, watchCreateReqFLen, watchCreateReqEmpty,
      List.length_nil, Nat.zero_add]; rw [Hlen0.1]; word)) $$ [$Hst $Hb] as %ok ⟨Hb, %c', Hst, %Hok⟩
  cases hd : watchReqDecodeD (uint.nat (W64 10000)) watchReqEmpty bs with
  | none =>
    rw [hd] at Hok; subst Hok
    wp_auto
    wp_alloc e as He
    wp_auto
    iapply HΦ
    rw [show watchReqDecodeC bs = none from hd]
    simp only
    iframe Hb
    isplitl [He]
    · iexists e
      iframe He
      ipureintro
      rfl
    · iapply watchReqDecSt_any; iexact Hst
  | some c'' =>
    rw [hd] at Hok
    obtain ⟨rfl, rfl⟩ := Hok
    have huf : watchReqUfOk c' := watchReqDecodeC_valid hd
    imod (watchReqDecSt_dec l c' huf ⊤) $$ Hst with Hst
    wp_auto
    iapply HΦ
    rw [show watchReqDecodeC bs = some c' from hd]
    simp only
    iframe Hb
    isplitr
    · ipureintro; first | rfl | trivial
    iexact Hst

end proof

end EtcdGrove
end Perennial
