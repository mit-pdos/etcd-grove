/-
**Witnesses of snap's `implOk` axioms** (etcd-grove#94 N4, 2026-12-15): `X.implSpec` of a concrete model
body, proved in every semantics instance (of the packages the model calls: `errors` for `SaveDBFrom`'s)
with Lean's three axioms only, so that reading the opaque `X.impl` as the model turns the axiom into a
theorem (coordinator-E 7742304004, 7742502006).
- `NewMessage`: the model allocates the `Message` literal of `rs`, the reader `rc` itself (Go wraps it in
  `ioutil.NewExactReadCloser`; the post's `msgRO` asks only for some reader streaming `rc`'s streams whose
  `Close` returns `snap.closeErr`, and `rc`'s own returns `nil`, `io.rcCloseOk`), `TotalSize = rcSize`
  (Go adds `proto.Size(rs)`; the post asks only that it is not negative) and a fresh `make(chan bool, 1)`.
- `ReleaseSnapDBs`: the model returns `nil`, having removed nothing (the post says nothing of removals).
- `SaveDBFrom`: the model returns `(0, errors.New(..))`, having read nothing (Go returns an error when the
  temporary file cannot be created, `db.go:42-45`); the post's success clause is vacuous.
`DBFilePath` has none (`notes/axiom-review/pinN4-snap.md`): its post's only failure needs `¬ dirReadOk ss`,
an opaque premise, so a model must return `snapDBPath sd id`, `%016x` of the index computed in GooseLang
with no `isPkgInit` of `fmt` in the precondition.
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

section newMessage
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.snap.Assumptions]

/-- `NewMessage`'s model: `&Message{Message: rs, ReadCloser: rc, TotalSize: rcSize, closeC: make(chan bool,
1)}`. -/
def snap.NewMessage.implModel : val :=
  LamV "rs" (Lam "rc" (Lam "sz"
    (Let "c" (App (App (Val (GoInstruction (FuncResolve go.make2
        [go.GoType.ChannelType go.ChanDir.sendrecv go.bool]))) (Val #())) (Val #(W64 1)))
    (App (Val (GoInstruction (GoAlloc _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Message.ty)))
      (App (Val (GoInstruction (CompositeLiteral
          _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Message.ty)))
        (LiteralValue [
          (KeyedElement (some (KeyField go!"Message")) (ElementExpression
            (go.GoType.PointerType _root_.Perennial.go_etcd_io.raft.v3.raftpb.Message.ty) (Var "rs"))),
          (KeyedElement (some (KeyField go!"ReadCloser")) (ElementExpression
            _root_.Perennial.io.ReadCloser.ty (Var "rc"))),
          (KeyedElement (some (KeyField go!"TotalSize")) (ElementExpression go.int64 (Var "sz"))),
          (KeyedElement (some (KeyField go!"closeC")) (ElementExpression
            (go.GoType.ChannelType go.ChanDir.sendrecv go.bool) (Var "c")))]))))))

/-- `NewMessage`'s model meets the axiom's statement. -/
theorem snap.NewMessage.implOk_witness :
    snap.NewMessage.implSpec (GF := GF) (hG := hG) snap.NewMessage.implModel := by
  intro ml st rc sz
  wp_start as ⟨#Hml, -, #Hrc, %Hsz⟩
  iapply wp_fupd
  wp_apply chan.wp_make2 (V := Bool) (W64 1) as %c %γc ⟨#Hch, %Hcap, Hoc⟩
  · ipureintro; word
  imod start_bag (V := Bool) (fun _ => iprop(True)) _ c γc (by simp) $$ Hch Hoc with #Hbag
  wp_alloc m as Hm
  iStructNamed Hm
  ipersist «Message»
  ipersist «ReadCloser»
  ipersist «TotalSize»
  ipersist «closeC»
  imodintro
  iapply HΦ
  iunfold io.rcCloseOk at Hrc
  icases Hrc with ⟨%ri, %Hri, #Hcl⟩
  isplitl
  · unfold msgIs msgRO
    imodintro
    isplitr
    · iexact «Message»
    isplitr
    · iexists sz; iframe «TotalSize»; ipureintro; exact Hsz.1
    isplitr
    · iexists rc, ri
      iframe «ReadCloser»
      isplitr
      · ipureintro; exact Hri
      isplitr
      · imodintro; iintro %Φ' H; iexact H
      imodintro
      iintro %Φ' !> - HΦ'
      iapply Hcl
      · itrivial
      inext
      iintro %err %Herr
      iapply HΦ'
      iunfold closeErr
      ileft; ipureintro; exact Herr
    isplitr
    · iexists c, γc; iframe «closeC» Hbag
    iexists st; iexact Hml
  iexists sz, c, γc
  iframe «TotalSize» Hbag
  unfold msgCloseC msgCloseRO
  imodintro
  iexact «closeC»

end newMessage

section rest
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `ReleaseSnapDBs`'s model: it returns `nil`, having removed nothing. -/
theorem snap.Snapshotter.ReleaseSnapDBs.implOk_witness :
    snap.Snapshotter.ReleaseSnapDBs.implSpec (GF := GF) (hG := hG)
      (λ: "s", λ: "sn", #GoInterface.nil : val) := by
  intro ss sn mp sd dq dq' md γd img Rm
  wp_start as ⟨-, Hsn, Hsm, -, -⟩
  iapply HΦ
  iframe Hsn Hsm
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
  intro ss sd rd Src Pre Φ e r0 id D γd img Rm T _
  wp_start as ⟨-, -, -, -, Hsrc, -, -, -⟩
  wp_apply (_root_.Perennial.errors.wp_New_errorString go!"snap: model") as %x ⟨_, #HM⟩
  try wp_auto
  iapply HΦ
  isplitr
  · iapply http.errorString_errStrOk x go!"snap: model" $$ HM
  iexists []
  rw [List.append_nil]
  iframe Hsrc
  iintro %Hnil
  cases Hnil

end rest

end EtcdGrove
end Perennial
