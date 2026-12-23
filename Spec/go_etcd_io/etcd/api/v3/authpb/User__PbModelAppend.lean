/-
`(*authpb.User).PbModelAppend(b, cached)` (#91 landing B2, 2026-12-23): appends `authUserEnc c` and returns
`nil`. Over the message's fields at any fraction and what they refer to (`authUserFields`, `authUserData`), so
that it serves a frozen and an owned message alike; with `cached`, under the sub-message's witness (its size is
read from its cache). The result must fit an `int` (`bs.length + authUserSize c < 2^48`), and the message must
marshal (its roles valid UTF-8, `authUserStrOk`: else the method returns an error). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.authpb.PbUser

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 EtcdPb

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev User.PbModelAppend.spec : Prop :=
  ∀ (l : Loc) (dq : DFrac) (r : AuthUserRefs) (c : AuthUserC) (b : GoSlice) (bs : List w8) (cached : Bool),
  l ≠ null → authUserStrOk c → bs.length + authUserSize c < 2 ^ 48 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ authUserFields l dq r ∗ authUserData r c ∗
      (if cached then authUserSubFresh r.options c else True) ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType authpb.User.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
      authUserFields l dq r ∗ authUserData r c ∗
      b' ↦* (bs ++ authUserEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }}

end spec

end EtcdGrove
end Perennial
