/-
**gogo/protobuf `proto`'s registration functions over `opaque` bodies** (etcd-grove#94 N10, 2026-12-15;
coordinator-E's batch plan 7742304004). Each, names-only, whose axiom named the table entry
(`Register*.lean`), is goose `trusted` (`Rabia/Code/github_com/gogo/protobuf/proto.toml`): its body is an
`opaque X.impl` (`Rabia/TrustedCode/github_com/gogo/protobuf/proto.lean`), the same in every semantics
instance, to which the package's `Assumptions` pin the entry (`FuncUnfold`). `X.implSpec impl` is the old
axiom's triple with the body `impl` in place of the entry, the axiom `X.implOk` is `X.implSpec X.impl`
(the argument: `Spec.lean`'s header and each file's), and the old names are theorems from them.
Witnesses: `ImplOkWitness.lean`.
-/
module

public import Rabia.Proof.github_com.gogo.protobuf.proto.Spec

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic

section stmts
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]

/-- `RegisterEnum("message.MsgType", ...)`'s triple (`RegisterEnum.lean`) of the body `impl` in place of
the table entry (etcd-grove#94 N10). -/
abbrev github_com.gogo.protobuf.proto.RegisterEnum.implSpecMsgType (impl : val) : Prop :=
  ∀ (σ : GMap GoString Bool) (nameMap valueMap : Loc),
    {{ (ownGoState σ : IProp GF) ∗
        globalAddr rabia.internal.message.MsgType_value ↦ valueMap }}
      (App (App (App (Val impl) (Val #(go!"message.MsgType"))) (Val #nameMap)) (Val #valueMap))
    {{ RET #(); ownGoState σ }}

/-- `RegisterFile`'s triple (`RegisterFile.lean`) of the body `impl` in place of the table entry
(etcd-grove#94 N10). -/
abbrev github_com.gogo.protobuf.proto.RegisterFile.implSpec (impl : val) : Prop :=
  ∀ (σ : GMap GoString Bool) (filename : GoString) (descriptor : GoSlice),
    {{ (ownGoState σ : IProp GF) }}
      (App (App (Val impl) (Val #filename)) (Val #descriptor))
    {{ RET #(); ownGoState σ }}

/-- `RegisterType`'s triple (`RegisterType.lean`) of the body `impl` in place of the table entry
(etcd-grove#94 N10). -/
abbrev github_com.gogo.protobuf.proto.RegisterType.implSpec (impl : val) : Prop :=
  ∀ (σ : GMap GoString Bool) (x : GoInterface) (name : GoString),
    {{ ⌜x ≠ interface.nil⌝ ∗ (ownGoState σ : IProp GF) }}
      (App (App (Val impl) (Val #x)) (Val #name))
    {{ RET #(); ownGoState σ }}

end stmts

section axioms
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]

/-- **Trust-boundary axiom** (`RegisterEnum.lean`'s header; until etcd-grove#94 N10 the axiom
`github_com.gogo.protobuf.proto.RegisterEnum.wp_proofMsgType`, over the table entry). -/
axiom github_com.gogo.protobuf.proto.RegisterEnum.implOkMsgType [go.Semantics] [_root_.Perennial.github_com.gogo.protobuf.proto.Assumptions] :
  github_com.gogo.protobuf.proto.RegisterEnum.implSpecMsgType (GF := GF)
    github_com.gogo.protobuf.proto.RegisterEnum.impl

/-- **Trust-boundary axiom** (`RegisterFile.lean`'s header; until etcd-grove#94 N10 the axiom
`github_com.gogo.protobuf.proto.RegisterFile.wp_proof`, over the table entry). -/
axiom github_com.gogo.protobuf.proto.RegisterFile.implOk [go.Semantics] [_root_.Perennial.github_com.gogo.protobuf.proto.Assumptions] :
  github_com.gogo.protobuf.proto.RegisterFile.implSpec (GF := GF)
    github_com.gogo.protobuf.proto.RegisterFile.impl

/-- **Trust-boundary axiom** (`RegisterType.lean`'s header; until etcd-grove#94 N10 the axiom
`github_com.gogo.protobuf.proto.RegisterType.wp_proof`, over the table entry). -/
axiom github_com.gogo.protobuf.proto.RegisterType.implOk [go.Semantics] [_root_.Perennial.github_com.gogo.protobuf.proto.Assumptions] :
  github_com.gogo.protobuf.proto.RegisterType.implSpec (GF := GF)
    github_com.gogo.protobuf.proto.RegisterType.impl

end axioms

end Perennial
