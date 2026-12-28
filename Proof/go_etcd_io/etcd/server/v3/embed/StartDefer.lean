/-
**`StartEtcd`'s deferred function** (`server/embed/etcd.go:117-129`; p2-su-start, 2026-12-25; Lean-first, no Rocq counterpart): at an error, it closes the
serving contexts that nothing serves, and the new `Etcd`, and the function returns nil for it; else it does nothing.

`startDefer` is a copy of the translation's text, with the variables' addresses for the variables, and its first comparison, `e == nil`, done: the proof of `StartEtcd` fails if it differs from the
translation.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.embed.StartParts
public import Proof.go_etcd_io.etcd.server.v3.verify.Env

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

section text
variable [GooseExts] [GoLocalContext] [GoGlobalContext] [GoSemanticsFunctions]

open _root_.Perennial.go_etcd_io.etcd.server.v3.embed in
/-- See the file header. -/
def embed.startDefer (e eP errP servingP : Loc) : Expr :=
  (App (Val exceptionDo)
  (App (App (Val exceptionSeq) (Lam BAnon
  (App (App (Val exceptionSeq) (Lam BAnon
  (App (App (Val exceptionSeq) (Lam BAnon
  (Let "$r0" (App (Val (GoInstruction (Convert go.untypedNil (go.GoType.PointerType Etcd.ty)))) (Val UntypedNil))
  (App (Val doExecute)
  (App (Val (GoInstruction (GoStore (go.GoType.PointerType Etcd.ty)))) (Pair (Val #eP) (Var "$r0")))))))
  (App (Val doExecute)
  (App (App (Val (GoInstruction (MethodResolve (go.GoType.PointerType Etcd.ty) go!"Close"))) (App (Val (GoInstruction (GoLoad (go.GoType.PointerType Etcd.ty)))) (Val #eP))) (Val #()))))))
  (If (App (Val (GoInstruction (GoUnOp GoNot go.bool))) (App (Val (GoInstruction (GoLoad go.bool))) (Val #servingP)))
  (Let "$range" (App (Val (GoInstruction (GoLoad (go.GoType.MapType go.string (go.GoType.PointerType serveCtx.ty))))) (App (Val (GoInstruction (StructFieldRef Etcd.ty go!"sctxs"))) (App (Val (GoInstruction (GoLoad (go.GoType.PointerType Etcd.ty)))) (Val #eP))))
  (Let "sctx" (App (Val (GoInstruction (GoAlloc (go.GoType.PointerType serveCtx.ty)))) (App (Val (GoInstruction (GoZeroVal (go.GoType.PointerType serveCtx.ty)))) (Val #())))
  (App (App (Val (map.forRange go.string (go.GoType.PointerType serveCtx.ty))) (Var "$range"))
  (Lam "$key"
  (Lam "$value"
  (App (App (Val exceptionSeq) (Lam BAnon
  (App (App (Val exceptionSeq) (Lam BAnon
  (App (Val doExecute)
  (App (App (Val (GoInstruction (MethodResolve (go.GoType.PointerType serveCtx.ty) go!"close"))) (App (Val (GoInstruction (GoLoad (go.GoType.PointerType serveCtx.ty)))) (Var "sctx"))) (Val #())))))
  (App (Val doExecute)
  (Var "$key")))))
  (App (Val doExecute)
  (App (Val (GoInstruction (GoStore (go.GoType.PointerType serveCtx.ty)))) (Pair (Var "sctx") (Var "$value"))))))))))
  (App (Val doExecute)
  (Val #()))))))
  (If (App (Val (GoInstruction (Convert go.untypedBool go.bool))) (If (Val #(decide (e = null))) (Val #true) (App (Val (GoInstruction (GoOp GoEquals go.error))) (Pair (App (Val (GoInstruction (GoLoad go.error))) (Val #errP)) (App (Val (GoInstruction (Convert go.untypedNil go.error))) (Val UntypedNil))))))
  (App (Val doReturn)
  (Val #()))
  (App (Val doExecute)
  (Val #())))))

end text

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS]
variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

/-- At an error, before the server runs; with `ETCD_VERIFY` unset, for `Close` (`embed.Etcd.Close.specEarly`). -/
abbrev embed.startDefer.lawFail (Lp Lc : GoInterface → IProp GF) : Prop :=
  ∀ (eP errP servingP e : Loc) (err : GoInterface) (c : go_etcd_io.etcd.server.v3.embed.Config) (us : embed.CfgURLs) (u : _root_.Perennial.net.url.URL),
  etcdVerifyUnset (hG := hG) → e ≠ null → err ≠ GoInterface.nil →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.embed ∗ eP ↦ e ∗ errP ↦ err ∗ servingP ↦ false ∗
      embed.ownEtcdEarly Lp (embed.ownServeCtx Lc c.logger' u) e c us u }}
    (embed.startDefer e eP errP servingP)
  {{ RET #(); eP ↦ null ∗ errP ↦ err }}

/-- With no error. -/
abbrev embed.startDefer.lawOk : Prop :=
  ∀ (eP errP servingP e : Loc),
  {{ (eP ↦ e ∗ errP ↦ GoInterface.nil : IProp GF) }}
    (embed.startDefer e eP errP servingP)
  {{ RET #(); eP ↦ e ∗ errP ↦ GoInterface.nil }}

end defs

end EtcdGrove
end Perennial
