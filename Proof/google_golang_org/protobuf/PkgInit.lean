/-
The package facts of protobuf-go's packages this repository translates names only (`internal/pragma`,
`internal/impl`, `runtime/protoimpl`, `reflect/protoreflect`, `encoding/protowire`, `proto`): `True`
(`proto` is translated from its model since #37's stage S3b, 2026-12-02: its entry points' bodies
read no variable a proof needs to own: `emptyBuf` is a `[0]byte` they slice, whose address is not
`nil` (`proto`'s one fact, since #37 S3c-generic), `errRequiredNotSet` is left unallocated by its
trusted no-op initializer). Raft v3.7's `raftpb` is
protobuf-go v2 (its messages hold `protoimpl`'s state; `raft` and `raftpb` call `proto.Clone`/`Marshal`/
`Unmarshal`/`Size`/`Equal`), etcd's generated messages import them, and so do `Dsverify/`'s QuePaxa
messages. Shared by every tree that imports them (L1, 2026-11-24: until then declared in raft's and
etcd cache's `Base.lean`, and again in `Dsverify/`; `KvRaft/` keeps a copy of its own, its
`Proof/google_golang_org/protobuf/PkgInit.lean`).
-/
module

public import GeneratedProof.google_golang_org.protobuf.proto
public import GeneratedProof.google_golang_org.protobuf.encoding.protowire
-- (#37 stage S3b) the message packages' `PbModel*` methods call pbcodec: its instance
public import Net.Proof.models_lab.pbcodec.Base
-- (2026-12-28) and their text methods pbtext, and the generated `String()`s prototext's `Format`
public import Net.Proof.models_lab.pbtext.Base
public import GeneratedProof.google_golang_org.protobuf.encoding.prototext
public import GeneratedProof.google_golang_org.protobuf.runtime.protoimpl
public import Perennial.Proof.sync.Base
public import Perennial.Proof.strconv.Base

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI

namespace google_golang_org.protobuf

section def_
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

instance internal_pragma_is_pkg_init_inst :
    IsPkgInit (IProp GF) pkg_id.google_golang_org.protobuf.internal.pragma :=
  define_is_pkg_init iprop(True)
instance internal_pragma_get_is_pkg_init_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.google_golang_org.protobuf.internal.pragma :=
  build_get_is_pkg_init_wf

instance reflect_protoreflect_is_pkg_init_inst :
    IsPkgInit (IProp GF) pkg_id.google_golang_org.protobuf.reflect.protoreflect :=
  define_is_pkg_init iprop(True)
instance reflect_protoreflect_get_is_pkg_init_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.google_golang_org.protobuf.reflect.protoreflect :=
  build_get_is_pkg_init_wf

instance encoding_prototext_is_pkg_init_inst :
    IsPkgInit (IProp GF) pkg_id.google_golang_org.protobuf.encoding.prototext :=
  define_is_pkg_init iprop(True)
instance encoding_prototext_get_is_pkg_init_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.google_golang_org.protobuf.encoding.prototext :=
  build_get_is_pkg_init_wf

instance internal_impl_is_pkg_init_inst :
    IsPkgInit (IProp GF) pkg_id.google_golang_org.protobuf.internal.impl :=
  define_is_pkg_init iprop(True)
instance internal_impl_get_is_pkg_init_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.google_golang_org.protobuf.internal.impl :=
  build_get_is_pkg_init_wf

/-- `protoimpl`'s fact (2026-12-28): the address of `X` is not `nil`, so that the generated `String()`s
(`protoimpl.X.MessageStringOf(x)`) can load it (an `impl.Export`, which has no field, so no other
resource); from its allocation's points-to (`typedPointsto_not_null`), as `proto`'s of `emptyBuf`. -/
instance runtime_protoimpl_is_pkg_init_inst :
    IsPkgInit (IProp GF) pkg_id.google_golang_org.protobuf.runtime.protoimpl :=
  define_is_pkg_init iprop(⌜globalAddr google_golang_org.protobuf.runtime.protoimpl.X ≠ null⌝)
instance runtime_protoimpl_get_is_pkg_init_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.google_golang_org.protobuf.runtime.protoimpl :=
  build_get_is_pkg_init_wf

instance encoding_protowire_is_pkg_init_inst :
    IsPkgInit (IProp GF) pkg_id.google_golang_org.protobuf.encoding.protowire :=
  define_is_pkg_init iprop(True)
instance encoding_protowire_get_is_pkg_init_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.google_golang_org.protobuf.encoding.protowire :=
  build_get_is_pkg_init_wf

/-- `proto`'s fact (#37 S3c-generic, 2026-12-03): `emptyBuf`'s address is not `nil`, so that the
non-nil `emptyBuf[:]` the model's `Marshal` returns for an empty encoding of a valid message
(`modelEmptyBytes`) is a non-nil slice (`proto.MarshalPb.spec`'s `l ≠ null → d ≠ slice.nil`); from
its allocation's points-to (`typedPointsto_not_null`), raft's `Init.lean`. -/
instance proto_is_pkg_init_inst :
    IsPkgInit (IProp GF) pkg_id.google_golang_org.protobuf.proto :=
  define_is_pkg_init iprop(⌜globalAddr google_golang_org.protobuf.proto.emptyBuf ≠ null⌝)
instance proto_get_is_pkg_init_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.google_golang_org.protobuf.proto :=
  build_get_is_pkg_init_wf

/-- `proto.emptyBuf`'s address is not `nil` (`proto`'s fact). -/
theorem proto_emptyBuf_of_pkgInit : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ⊢
    ⌜globalAddr google_golang_org.protobuf.proto.emptyBuf ≠ null⌝ := by
  refine (isPkgInit_access (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto).trans ?_
  show iprop(⌜globalAddr google_golang_org.protobuf.proto.emptyBuf ≠ null⌝) ⊢ _
  exact .rfl

/-- `protoimpl.X`'s address is not `nil` (`protoimpl`'s fact). -/
theorem protoimpl_X_of_pkgInit :
    isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.runtime.protoimpl ⊢
    ⌜globalAddr google_golang_org.protobuf.runtime.protoimpl.X ≠ null⌝ := by
  refine (isPkgInit_access (PROP := IProp GF) pkg_id.google_golang_org.protobuf.runtime.protoimpl).trans ?_
  show iprop(⌜globalAddr google_golang_org.protobuf.runtime.protoimpl.X ≠ null⌝) ⊢ _
  exact .rfl

/-- `protoimpl.X`, an empty struct, can be loaded: its points-to says only that its address is not `nil`. -/
theorem protoimpl_X_load :
    isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.runtime.protoimpl ⊢
    globalAddr google_golang_org.protobuf.runtime.protoimpl.X ↦□
      (google_golang_org.protobuf.internal.impl.Export.mk) := by
  refine protoimpl_X_of_pkgInit.trans ?_
  rw [typedPointsto_unseal_eq]
  iintro %H
  isplitr
  · simp only [typedPointstoDef]
    itrivial
  · ipureintro; exact H

end def_

end google_golang_org.protobuf

end Perennial
