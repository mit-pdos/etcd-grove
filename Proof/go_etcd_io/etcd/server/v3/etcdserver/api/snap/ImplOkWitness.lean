/-
**Witnesses of snap's `implOk` axioms** (etcd-grove#94 N4, 2026-12-15): `X.implSpec` of a concrete model
body, proved in every semantics instance (of the packages the model calls: `errors` for `SaveDBFrom`'s)
with Lean's three axioms only, so that reading the opaque `X.impl` as the model turns the axiom into a
theorem (coordinator-E 7742304004, 7742502006).
- `ReleaseSnapDBs`: the model returns `nil`, having removed nothing (the post says nothing of removals).
- `SaveDBFrom`: the model returns `(0, errors.New(..))`, having read nothing (Go returns an error when the
  temporary file cannot be created, `db.go:42-45`); the post's success clause is vacuous.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.snap.ImplOk
public import Proof.go_etcd_io.raft.v3.InvPbMsg
public import Proof.errors.ErrStr

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode snap

section rest
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `ReleaseSnapDBs`'s model: it returns `nil`, having removed nothing. -/
theorem snap.Snapshotter.ReleaseSnapDBs.implOk_witness :
    snap.Snapshotter.ReleaseSnapDBs.implSpec (GF := GF) (hG := hG)
      (λ: "s", λ: "sn", #GoInterface.nil : val) := by
  intro ss sn mp sd dq dq' md γd γh q img Rm
  wp_start as ⟨-, Hsn, Hsm, -, Hsh, -⟩
  iapply HΦ
  iframe Hsn Hsm Hsh
  ipureintro
  left; rfl

/-- `SaveDBFrom`'s model: `return 0, errors.New("snap: model")`, having read nothing. -/
def snap.Snapshotter.SaveDBFrom.implModel : val :=
  LamV "s" (Lam "r" (Lam "id"
    (Let "e" (App (App (Val (GoInstruction (FuncResolve _root_.Perennial.errors.New []))) (Val #()))
      (Val #(go!"snap: model")))
    (Pair (Val #(W64 0)) (Var "e")))))

/-- `SaveDBFrom`'s model meets the axiom's statement. -/
theorem snap.Snapshotter.SaveDBFrom.implOk_witness [_root_.Perennial.errors.Assumptions] :
    snap.Snapshotter.SaveDBFrom.implSpec (GF := GF) (hG := hG) snap.Snapshotter.SaveDBFrom.implModel := by
  intro ss sd rd Src Pre Φ e r0 id D γd γh q img Rm T _
  wp_start as ⟨-, -, Hsh, -, -, Hsrc, -, -, -⟩
  wp_apply (_root_.Perennial.errors.wp_New_errorString go!"snap: model") as %x ⟨_, #HM⟩
  try wp_auto
  iapply HΦ
  isplitr
  · iapply http.errorString_errStrOk x go!"snap: model" $$ HM
  iframe Hsh
  iexists []
  rw [List.append_nil]
  iframe Hsrc
  iintro %Hnil
  cases Hnil

end rest

end EtcdGrove
end Perennial
