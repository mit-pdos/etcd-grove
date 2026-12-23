/-
**`authpb.Role`'s generated codec methods, linked** (#91 landing B2, 2026-12-23): their proofs applied to their
callees', `Permission`'s (`PbPermissionCodecOkLinked.lean`), `models.lab`'s `pbcodec` (`Net/Proof/models_lab/Results.lean`)
and `sync/atomic` (Perennial's `Link`), for `proto.MarshalRole` and `proto.UnmarshalRole` (the server's `Link.lean`).
None rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module.
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.authpb.PbPermissionCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.authpb.Role__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.authpb.Role__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.authpb.Role__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.authpb.Role__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.authpb.Role__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.authpb.Role__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.authpb.Role__PbModelUnmarshal

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 EtcdPb

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]
variable [models_lab.pbcodec.Assumptions]

open models_lab.pbcodec in
theorem Role.wp_PbModelSize : Role.PbModelSize.spec (GF := GF) (hG := hG) :=
  Role.PbModelSize.wp_proof SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 Permission.wp_PbModelSize

open models_lab.pbcodec in
theorem Role.wp_PbModelAppend : Role.PbModelAppend.spec (GF := GF) (hG := hG) :=
  Role.PbModelAppend.wp_proof AppendTag.wp AppendVarint.wp AppendBytes.wp Permission.wp_PbModelSize
    Permission.wp_PbModelAppend

theorem Role.wp_PbModelIsInit : Role.PbModelIsInit.spec (GF := GF) (hG := hG) :=
  Role.PbModelIsInit.wp_proof

theorem Role.wp_PbModelIsNil : Role.PbModelIsNil.spec (GF := GF) (hG := hG) :=
  Role.PbModelIsNil.wp_proof

open models_lab.pbcodec in
theorem Role.wp_PbModelUnmarshal : Role.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  Role.PbModelUnmarshal.wp_proof
    (Role.PbModelDecode.wp_proof ConsumeFieldTag.wp
      (Role.PbModelDecodeField.wp_proof ConsumeBytes.wp CopyBytesOrNil.wp SkipField.wp AppendTag.wp
        Permission.wp_PbModelDecode))

end linked

-- the axioms of the checks: Lean's only
#print axioms Role.wp_PbModelSize
#print axioms Role.wp_PbModelAppend
#print axioms Role.wp_PbModelUnmarshal

end EtcdGrove
end Perennial
