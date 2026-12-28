/-
`Spec/go_etcd_io/etcd/api/v3/etcdserverpb/Compare__PbModelTextFields.lean` with the length forgotten.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.Compare__PbModelTextFields

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.api.v3

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

theorem Compare.PbModelTextFields.any (h : Compare.PbModelTextFields.spec (GF := GF) (hG := hG)) :
    ∀ (l e : Loc),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗ Compare.textRo l ∗ models_lab.pbtext.ownEncoder e }}
      (App (Val (l @!! go.GoType.PointerType etcdserverpb.Compare.ty @!! go!"PbModelTextFields")) (Val #e))
    {{ RET #(); models_lab.pbtext.ownEncoder e }} := by
  intro l e
  iintro %Φ ⟨#Hp, #Hl, He⟩ HΦ
  iunfold Compare.textRo at Hl
  icases Hl with ⟨%k, #Hl⟩
  iunfold models_lab.pbtext.ownEncoder at He
  icases He with ⟨%n, He⟩
  wp_apply (h l e n k) $$ [$Hp $Hl $He] as He
  iapply HΦ
  iapply models_lab.pbtext.ownEncoder_intro $$ He

end laws

end EtcdGrove
end Perennial
