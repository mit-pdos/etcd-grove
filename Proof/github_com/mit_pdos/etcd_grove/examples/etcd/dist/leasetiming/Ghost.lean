/-
Lean-first (no Rocq counterpart).

# Class T's fixed ghost state and slot update (`notes/lease-timing-scw-proof.md`, "Phase 5")

The coordinator's decision (a) (#90, option 1): one fixed slot update `ltUpd γ` for the machines' service, at the
start's names `γ : LtNames`, which the start's shares quantify (`∃ γ`, agreed through `svcAddr` as the view `Γ` is).

- **The model's ghost variable**: `ltLib γ s` (lintest's half, the orchestrator's `libState`) and the other half in the
  machines' invariant `ltInv γ Γ`, both over a countable encoding of the model state, `ltEnc s`: the registers of the
  workload's keys `ltKeys "lt/" 3` (the model state `LtSt` is a function, not countable; `Gen` makes only those keys,
  so the model never reads another, `ltS`'s `ioOk`).
- **The slot update `ltUpd γ Γ x Φ`** (`ltSvc`'s `upd`; the design's, "The service" above), by the input's kind:
  - a Put (`KPut`): the model's atomic update `ltAU γ x Φ` (the far side commits a step `(x, o)` of the model on
    `ltLib γ`), or **the lost-write alternative** `ltLostWrite γ x ∗ ∀ o, Φ o` (`Do`'s prophecy says the call gets no
    answer: the orchestrator committed the unknown output itself and hands the write's resource to the far side);
  - a Get (`KGet`): the atomic update, or `□ ∀ o, Φ o` (a read's other attempts, `Do.spec_svc`'s `□ S.upd i Fu`);
  - any other kind (Renew, Release, Idle): `∀ o, Φ o` (the model's step is the identity for every output).
- **The masks**: `ltAU` at `⊤ ∖ ltEapp`, `ltEapp` the server's raft commit and KV names and the machines' invariant's
  (`ltN`), disjoint from lintest's (`lintestN_ltEapp`).
- **`ltK γ Γ`**: the orchestrator's part of class T's share beside the services: `ltLib γ` at the model's initial
  state and `ltKV γ Γ`, the KV-dependent part.

**Gaps (named; none assumed):**
- `ltLostWrite γ x`, the lost-write alternative's resource (R1's pending token for `x`'s value), is `True`: R1's ghost
  state is not designed (blocked with the KV half, #90). A machine that takes the alternative writes the KV with no
  model step; R1 needs the token. So `CacheOp`/`WriterOp`'s proofs (`sorry`) need it defined first.
- `ltInvKV γ Γ s` (the invariant's KV half: the KV state, R1, R2) and `ltKV γ Γ` are `True` until the KV ruling (#90).
  Redefining the three touches only class T's modules.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Wire
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.RunLaw
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.DistViewDef
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.lintest.Defs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRequest
public import Perennial.Ghost.GhostVar

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace leasetiming

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net etcd_dist
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming
open github_com.mit_pdos.etcd_grove.examples.lib.remote
open go_etcd_io.etcd.server.v3.etcdserver

section pure
variable [GooseExts]

instance Reg.countable : Pos.Countable Reg :=
  .ofInjective (fun r : Reg => Pos.Countable.encode (r.cur, r.pend))
    (fun a b h => by
      cases a; cases b
      have := Pos.encode_inj h
      simp only [Prod.mk.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      rfl)

/-- **The model state's encoding**: the registers of the workload's keys (see the file header). -/
def ltEnc (s : LtSt) : List Reg := (ltKeys go!"lt/" (W64 3)).map s

/-- The start's ghost names of class T (see the file header). -/
structure LtNames where
  lib : GName

/-- The machines' invariant's namespace. -/
def ltN : Namespace := nroot.@"leaseTiming"

/-- **The atomic updates' mask** (see the file header). -/
def ltEapp : CoPset := ↑srvRaftN ∪ ↑kvN ∪ ↑ltN

/-- lintest's namespace is outside `ltEapp`. -/
theorem lintestN_ltEapp : (↑lintest.lintestN : CoPset) ⊆ ⊤ \ ltEapp := by
  intro p hp
  change p ∈ (↑(nroot.@"lintest") : CoPset) at hp
  simp only [ltEapp, srvRaftN, kvN, ltN, CoPset.in_diff, CoPset.in_union, not_or]
  refine ⟨CoPset.mem_full, ⟨?_, ?_⟩, ?_⟩
  · intro h
    exact ndot_ne_disjoint nroot (show "lintest" ≠ "raft_commit" by decide) p ⟨hp, h⟩
  · intro h
    exact ndot_ne_disjoint nroot (show "lintest" ≠ "server_kv" by decide) p ⟨hp, h⟩
  · intro h
    exact ndot_ne_disjoint nroot (show "lintest" ≠ "leaseTiming" by decide) p ⟨hp, h⟩

end pure

section ghost
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS .hasLC GF]

attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **lintest's half of the model's ghost variable** (the orchestrator's `libState`). -/
def ltLib (γ : LtNames) (s : LtSt) : IProp GF := ghostVar γ.lib (1 : Qp).half (ltEnc s)

/-- **The invariant's KV half** (the KV state, R1, R2): `True` until the KV ruling (a gap, see the file header). -/
def ltInvKV (_γ : LtNames) (_Γ : DistView) (_s : LtSt) : IProp GF := iprop(True)

/-- **The machines' invariant** (see the file header): the model's other half and the KV half. -/
def ltInv (γ : LtNames) (Γ : DistView) : IProp GF :=
  inv ltN iprop(∃ s : LtSt, ghostVar γ.lib (1 : Qp).half (ltEnc s) ∗ ltInvKV γ Γ s)

instance ltInv_persistent (γ : LtNames) (Γ : DistView) : Persistent (ltInv (Gg := Gg) γ Γ) := by
  unfold ltInv; infer_instance

/-- **The model's atomic update** for the input `x` (see the file header). -/
def ltAU (γ : LtNames) (x : Input) (Φ : Output → IProp GF) : IProp GF :=
  iprop(AU <{ ∃∃ (s : LtSt), ltLib γ s }> @ ⊤ \ ltEapp, ∅
    <{ ∀∀ (o : Output) (s' : LtSt), ltLib γ s' ∗ ⌜ltStep s x o = some s'⌝, COMM Φ o }>)

/-- **The lost-write alternative's resource**: `True`, a gap (see the file header). -/
def ltLostWrite (_γ : LtNames) (_x : Input) : IProp GF := iprop(True)

/-- **The machines' slot update** (see the file header). -/
def ltUpd (γ : LtNames) (_Γ : DistView) (x : Input) (Φ : Output → IProp GF) : IProp GF :=
  if x.Kind' = W64 1 then iprop(ltAU γ x Φ ∨ (ltLostWrite γ x ∗ ∀ o, Φ o))
  else if x.Kind' = W64 0 then iprop(ltAU γ x Φ ∨ □ ∀ o, Φ o)
  else iprop(∀ o, Φ o)

/-- **The orchestrator's KV-dependent part**: `True` until the KV ruling (a gap, see the file header). -/
def ltKV (_γ : LtNames) (_Γ : DistView) : IProp GF := iprop(True)

/-- **The orchestrator's part of class T's share** beside the services (see the file header). -/
def ltK (γ : LtNames) (Γ : DistView) : IProp GF := iprop(ltLib γ ltInit ∗ ltKV γ Γ)

/-- **The allocation**: fresh names, the orchestrator's `ltK` and the machines' invariant. -/
theorem lt_alloc (Γ : DistView) : ⊢ |={⊤}=> ∃ γ : LtNames, ltK (Gg := Gg) γ Γ ∗ ltInv (Gg := Gg) γ Γ := by
  imod ghostVar_alloc (GF := GF) (ltEnc ltInit) with ⟨%g, Hg⟩
  ihave ⟨H1, H2⟩ := (ghostVar_split_half g 1 (ltEnc ltInit)).1 $$ Hg
  imod (inv_alloc ltN ⊤ iprop(∃ s : LtSt, ghostVar g (1 : Qp).half (ltEnc s) ∗ ltInvKV ⟨g⟩ Γ s)) $$ [H2]
    with #Hi
  · iexists ltInit
    iframe
    iunfold ltInvKV
    itrivial
  imodintro
  iexists ⟨g⟩
  isplitl [H1]
  · iunfold ltK
    iunfold ltLib
    iframe
    iunfold ltKV
    itrivial
  · iunfold ltInv
    iexact Hi

end ghost

end leasetiming
end EtcdGrove
end Perennial
