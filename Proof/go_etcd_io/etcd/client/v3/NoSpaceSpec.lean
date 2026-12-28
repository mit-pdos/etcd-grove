/-
**The methods that never answer the no-space text** (#89, 2026-12-24): `neverNoSpace Spec` is the gRPC spec `Spec` whose
caller need not say what becomes of its call at the description `etcdserver: mvcc: database space exceeded`
(`noSpaceDesc`). etcd's `Range`, `DeleteRange` and `Compact` are served at it: none of them goes through the quota's
appliers' checks (`v3rpc/quota.go`, `apply/quota.go`: `Put`, `Txn`, `LeaseGrant`), so a client that reads the text from
one of them has met a bug. `Put`, `Txn` and `LeaseGrant` may answer it, and their specs' error outcome holds at every
description but the KV refusals', this one included.

A spec's error outcome is a premise of its caller, so `neverNoSpace Spec` is the weaker premise: a caller at `Spec` is
one at `neverNoSpace Spec` when `Spec` is monotone in its error outcome, as each of these is.

Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.KVServiceV

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace client

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section defs
variable {GF : BundledGFunctors}

/-- **The error outcome `Ψe` at every description but the no-space one.** -/
abbrev butNoSpace (Ψe : GoString → IProp GF) : GoString → IProp GF :=
  fun d => iprop(⌜d ≠ go_etcd_io.etcd.cache.v3.noSpaceDesc⌝ → Ψe d)

/-- **`Spec`, never answered with the no-space text**: its caller gives `Spec`'s premise with the error outcome only at
the other descriptions. -/
def neverNoSpace {Q R : Type} (Spec : GrpcMd → Q → (R → IProp GF) → (GoString → IProp GF) → IProp GF) :
    GrpcMd → Q → (R → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun md m Φ Ψe => Spec md m Φ (butNoSpace Ψe)

theorem butNoSpace_all (Ψe : GoString → IProp GF) : □ (∀ d, Ψe d) ⊢ □ ∀ d, butNoSpace Ψe d := by
  iintro #H !> %d -
  iapply H

end defs

section specs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

theorem etcdRangeSpecV_never (γk : KVNames) : ∀ md o Φ Ψe,
    etcdRangeSpecV (GF := GF) γk md o Φ Ψe ⊢ neverNoSpace (etcdRangeSpecV γk) md o Φ Ψe := by
  intro md o Φ Ψe
  unfold neverNoSpace etcdRangeSpecV
  iintro ⟨H1, #H2, %Q, H3, H4, H5⟩
  isplitl [H1]
  · iintro %h
    iapply butNoSpace_all
    iapply H1 $$ %h
  isplitr
  · iintro !> %d %h1 %h2 %h3 -
    iapply H2 $$ %d %h1 %h2 %h3
  iexists Q
  iframe H3 H5
  isplit
  · icases H4 with ⟨H4, -⟩
    iintro H -
    iapply H4 $$ H
  · icases H4 with ⟨-, H4⟩
    iintro H -
    iapply H4 $$ H

theorem etcdRangeSpecVF_never (γk : KVNames) (fl : Nat → IProp GF) : ∀ md o Φ Ψe,
    etcdRangeSpecVF (GF := GF) γk fl md o Φ Ψe ⊢ neverNoSpace (etcdRangeSpecVF γk fl) md o Φ Ψe := by
  intro md o Φ Ψe
  unfold neverNoSpace etcdRangeSpecVF
  iintro ⟨%n, Hn, H⟩
  iexists n
  iframe Hn
  iapply (show etcdRangeSpecV (GF := GF) γk md o _ Ψe ⊢ etcdRangeSpecV γk md o _ (butNoSpace Ψe) from
    etcdRangeSpecV_never γk md o _ Ψe) $$ H

/-- A caller at the view's `Range` is one at the member's with its floor, never answered with the no-space text. -/
theorem etcdRangeSpecV_VF_never (γk : KVNames) (fl : Nat → IProp GF) : ∀ md o Φ Ψe,
    neverNoSpace (etcdRangeSpecV (GF := GF) γk) md o Φ Ψe ⊢ neverNoSpace (etcdRangeSpecVF γk fl) md o Φ Ψe :=
  fun md o Φ Ψe => etcdRangeSpecV_VF γk fl md o Φ (butNoSpace Ψe)

theorem etcdDeleteSpecVW_never (γk : KVNames) (wl : Option KVWl) : ∀ md o Φ Ψe,
    etcdDeleteSpecVW (GF := GF) γk wl md o Φ Ψe ⊢ neverNoSpace (etcdDeleteSpecVW γk wl) md o Φ Ψe := by
  intro md o Φ Ψe
  unfold neverNoSpace etcdDeleteSpecVW etcdDeleteSpecV
  iintro ⟨Hw, H1, H⟩
  iframe Hw H
  iapply butNoSpace_all $$ H1

theorem etcdCompactSpecV_never (γk : KVNames) : ∀ md o Φ Ψe,
    etcdCompactSpecV (GF := GF) γk md o Φ Ψe ⊢ neverNoSpace (etcdCompactSpecV γk) md o Φ Ψe := by
  intro md o Φ Ψe
  unfold neverNoSpace etcdCompactSpecV
  iintro ⟨H1, H⟩
  iframe H
  iapply butNoSpace_all $$ H1

end specs

end client
end EtcdGrove
end Perennial
