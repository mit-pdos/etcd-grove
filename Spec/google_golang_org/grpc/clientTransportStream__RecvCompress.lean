/-
`s.RecvCompress()` (the grpc model's `model_transport.go`, ClientStream.RecvCompress): `waitOnHeader`, then
`recvCompress`, read with no lock: frozen once the header channel is closed (the design's C-F7).
Pre as `waitOnHeader`'s. Lean-first (#81 group C, row 17).
-/
module

public import Proof.google_golang_org.grpc.InvGrpcCliConn

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Net go_etcd_io.etcd.cache.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [HasExt netExt] [π : NetProtoGS] [σs : NetSlotGS]

/-- See the file header. -/
abbrev grpc.clientTransportStream.RecvCompress.spec : Prop :=
  ∀ (s : Loc) (cs : CliStream) (Svc : GrpcSvc GF) (Pc : Proto GF) (fs : List (GoString × GoString))
    (κ : CallNames) (ent : GrpcSvcEntry GF) (γ : CliConnNames) (E : CliSt → IProp GF)
    (I : List google_golang_org.grpc.recvMsg → IProp GF) (ci : GoInterfaceOk)
    (cd : _root_.Perennial.context.ContextDesc (IProp GF)),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗
      cliStreamH s cs Svc Pc fs κ ent γ E I ∗ cliCtxOk cs ci cd ∗ cliRstOk γ ∗
      (∀ (σ : CliSt) (e : GoInterface) (st : Loc) (c : w32) (msg : GoString),
          ⌜σ.state ≠ W32 3⌝ -∗ ⌜srvEndErr e ∧ hasGRPCStatus e⌝ -∗ statusErrOk e -∗
          ⌜(#c : val) ≠ google_golang_org.grpc.codes.OK⌝ -∗ convStatusIs st c msg -∗ □ cd.PDone -∗
          E σ ={⊤}=∗ E (cliEndSt σ st σ.trl) ∗ ∀ items, I items ={⊤}=∗ I (items ++ [endItem e])) }}
    (App (Val (s @!! go.GoType.PointerType google_golang_org.grpc.clientTransportStream.ty @!!
      go!"RecvCompress")) (Val #()))
  {{ (v : GoString), RET #v;
      structFieldRef google_golang_org.grpc.clientTransportStream go!"recvCompress" s ↦□ v }}

end spec

end EtcdGrove
end Perennial
