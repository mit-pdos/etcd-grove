/-
Lean-first (no Rocq counterpart).

# kvremote: the case `Node`'s proof leaves open (P5; kvscw-tw22, #84, 2026-12-06)

A client machine's operation is `txnwork.Call` on the wire input `x` with the slot's update (`slotUpd`).
For a writing transaction with a keep-lease put (`txnKeepW`: Gen's IgnoreLease puts in a transaction,
which `txnPlain` does not admit), `txn.Commit.spec`'s update (`txnUpd`) has no arm, so `Call` cannot be
given one; the same case is `Apply`'s `txnKeepWrite_pending` (txnwork's `ApplySteps.lean`). Until P5 is
decided (kvscw `srv-status.md` "## p5", `post-p5b.md`), `Node.wp_proofT` takes that call's triple as a
law, `nodeKeepWrite_pending.law`: the operation's triple (`opMaybe`'s) at such an input. Nothing proves it
yet, so `Node`'s linked result waits on P5 (`Link.lean` is not regenerated).

Defs tier (no proof of a function).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.NodeUpd
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.KVClientDist
public import Perennial.Proof.errors.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote

open Iris Iris.BI Net
open EtcdGrove EtcdGrove.etcd_txnlin EtcdGrove.etcd_dist
open github_com.mit_pdos.etcd_grove.examples.lib.txnwork
open github_com.mit_pdos.etcd_grove.examples.lib.remote

section law
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [π : NetProtoGS] [ρ : RemoteGS]

/-- **The case left open** (see the file header): `Call` of a writing transaction with a keep-lease put,
at a client of the view, with the slot's update, answers an output with `Ψ` of it or the unknown output. -/
abbrev nodeKeepWrite_pending.law : Prop :=
  ∀ (G : InM → Prop) (T : KVState → IProp GF) (cl api : Loc) (eps : List GoString)
    (V : client.WEnv GF) (Γ : DistView) (y : Input) (x : VIn G) (Ψ : VOut → IProp GF),
  (∀ (x : VIn G) (σ : KVState), T σ ∗ ⌜kvRoom σ⌝ ⊢ |==> T (srvStep x.1 σ)) →
  Γ.auth = false → errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty → txnKeepW x.1 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗
      (inOwn y x.1 ∗ kvClientAt cl api eps V Γ ∗
        slotUpd (Gg := hG.goose_globalGS) (kvR (GF := GF) G (kvSysT Γ.kv T) kvEop) x Ψ) }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Call)) (Val #cl))
      (Val #(boxIn y)))
  {{ (v : GoInterface), RET #v; levelTok 0 ∗
      ((∃ o, (kvR (GF := GF) G (kvSysT Γ.kv T) kvEop).ovAt v o ∗ Ψ o) ∨ ⌜v = boxOut errOut⌝) }}

end law

end github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote
end Perennial
