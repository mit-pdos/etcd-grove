module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.Member__IsStarted

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem membership.Member.IsStarted.wp_proof :
    membership.Member.IsStarted.spec (GF := GF) (hG := hG) := by
  intro m v
  wp_start as Hm
  iunfold membership.memberOwnV at Hm
  icases Hm with ⟨%Hnn, %pu, %cu, Hid, Hpu, Hil, Hnm, Hcu, Hpus, Hcus⟩
  wp_auto
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hlen
  iapply HΦ
  isplitl
  · iunfold membership.memberOwnV
    isplitr; (ipureintro; exact Hnn)
    iexists pu, cu
    iframe
  ipureintro
  have hzero : W64 v.name.length = W64 0 ↔ v.name = [] := by
    constructor
    · intro hz
      exact List.eq_nil_of_length_eq_zero (by word)
    · intro hn
      rw [hn]; rfl
  simpa [membership.memberStarted] using hzero

end proof

end EtcdGrove
end Perennial
