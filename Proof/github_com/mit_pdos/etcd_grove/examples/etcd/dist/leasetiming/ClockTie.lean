/-
Lean-first (no Rocq counterpart).

# The KV names' clock mirrors the clock extension's real time (#90, P3)

The server's promise vocabulary (`validUntilK`, `expiryEvK`, `realTimeLbK`, `InvRequest.lean`) is at the KV names'
clock name `Γ.kv.clk`, at the program's `AllG`; a client reads the clock extension's real time (`ownRealTime`,
`realTimeLb`, at `gooseClockGlobalGS`, whose `AllG` is the extension's own: Perennial's `goose_init` allocates the
extensions' ghost state from `goosePreGExts`, apart from `goosePreGAllG`, so the two cannot be proved one). The tie is a
**mirror** (coordinator-E's ruling, #84 7577991271, option (a); it supersedes the structure equation of #84 7551496298,
`notes/decisions.md`, "The clock tie is a mirror invariant"; ledger 2026-12-10): an invariant holding an authority over
the KV names' clock at some `n` with the extension's `realTimeLb n`, so every KV-level real-time bound is below the
extension's real time.

- `clockMirror c`, `clockTieInv γk`, `clockMirror_alloc` (`ClockMirror.lean`, below the nodes' invariant, which carries
  it in the node's share `ltNodeShare`): the mirror at clock name `c`, its invariant at `γk.clk` (persistent: what the
  cache's specs take, `CacheOp.spec`, `Node.specSvc`), and the start's allocation of a fresh one.
- `clockTieInv_lb`: a KV-level bound `realTimeLbK γk X` is below the extension's authority `ownRealTime τ`.
- `ltNode_cachedRead`: the cached read (from `OwnOps.lean`, restated over `ownRealTime` and the mirror).

Defs tier.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.OwnOps
public import GooseLang.Ext.Clock.EnvAssumption
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ClockMirror

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace leasetiming

open Iris Iris.BI Iris.ProofMode Clock
open go_etcd_io.etcd.server.v3.etcdserver etcd_dist
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming

/-- The mirror is apart from the nodes' invariant. -/
theorem clockTieN_ltNodeN : (↑clockTieN : CoPset) ⊆ ⊤ \ ↑ltNodeN := by
  intro p hp
  change p ∈ (↑(nroot.@"clockTie") : CoPset) at hp
  simp only [CoPset.in_diff]
  refine ⟨CoPset.mem_full, ?_⟩
  intro h
  change p ∈ (↑(nroot.@"ltNode") : CoPset) at h
  exact ndot_ne_disjoint nroot (show "clockTie" ≠ "ltNode" by decide) p ⟨hp, h⟩

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **A KV-level real-time bound is below the extension's real time.** -/
theorem clockTieInv_lb (γk : KVNames) (E : CoPset) (hE : (↑clockTieN : CoPset) ⊆ E) (τ : Nat) (X : Rat) :
    clockTieInv γk ⊢ ownRealTime (G := hG.goose_globalGS) τ -∗ realTimeLbK γk X ={E}=∗
      ownRealTime (G := hG.goose_globalGS) τ ∗ ⌜X ≤ (τ : Rat)⌝ := by
  have := hE
  iintro #Hi Ho #Hl
  unfold clockTieInv
  iinv Hi with >Hm Hclose
  iunfold clockMirror at Hm
  icases Hm with ⟨%n, Ha, #Hn⟩
  ihave ⟨⟨Ha, -⟩, %h1⟩ := persistent_entails_left
    (show realTimeAuth (GF := GF) ⟨hG.goose_globalGS.gooseAllG, γk.clk⟩ n ∗ realTimeLbK γk X ⊢ ⌜X ≤ (n : Rat)⌝ from
      realTimeAuthK_lb γk n X) $$ [Ha]
  · isplitl [Ha]
    · iexact Ha
    · iexact Hl
  ihave ⟨⟨Ho, -⟩, %h2⟩ := persistent_entails_left (realTimeLb_valid (G := hG.goose_globalGS) τ n) $$ [Ho]
  · isplitl [Ho]
    · iexact Ho
    · iexact Hn
  imod Hclose $$ [Ha] with -
  · inext
    unfold clockMirror
    iexists n
    isplitl [Ha]
    · iexact Ha
    · iexact Hn
  imodintro
  iframe Ho
  ipureintro
  exact Rat.le_trans h1 (by exact_mod_cast h2)

/-- **The cached read** (`OwnOps.lean`'s, at the extension's real time under the mirror): at a moment the real time `τ`
is below the owner's promise `X` (the clock's reading before the cache's deadline, `deadlineOk`), the owner's entry
cannot be in its expiry branch (the expiry evidence would put real time at `X`, `clockTieInv_lb`), so its ownership
branch holds: the base's `k` is the cached `v`, and the slot update (a Get's) fires at `v`. -/
theorem ltNode_cachedRead
    (γ : LtNames) (γn : LtNodeNames) (Γ : DistView) (i : Input) (hk0 : i.Kind' = W64 0)
    (hin : ltInOk i) (L : w64) (v : GoString) (X : Rat) (τ : Nat) (hτ : (τ : Rat) < X) (Φ : Output → IProp GF)
    (hS3 : ClockStepSat ReadingCond) :
    inv ltNodeN (ltNodeBody (GF := GF) γ γn Γ) ⊢ clockTieInv Γ.kv -∗ □ ltLin γ ltEop i Φ -∗
      L ↪[γn.o] (some (i.Key', v) : Option (GoString × GoString)) -∗ validUntilK Γ.kv L X -∗
      ownRealTime (G := hG.goose_globalGS) τ ={⊤}=∗
      ownRealTime (G := hG.goose_globalGS) τ ∗ L ↪[γn.o] (some (i.Key', v) : Option (GoString × GoString)) ∗
        Φ (cachedOut v) := by
  have hsub : (⊤ \ ltEop : CoPset) ⊆ ⊤ \ ↑ltNodeN := by
    intro p hp
    simp only [ltEop, CoPset.in_diff, CoPset.in_union, not_or] at hp ⊢
    exact ⟨hp.1, hp.2.2⟩
  unfold ltLin
  iintro #Hinv #Htie #HL Hel #Hv Ht
  iinv Hinv with >Hi Hclose
  iunfold ltNodeBody at Hi
  icases Hi with ⟨%σ, %st, Hσ, Hb, %Htie', Ho⟩
  iunfold ltOwn at Ho
  icases Ho with ⟨%M, Ha, Hm⟩
  ihave %hM := ghost_map_lookup $$ Ha Hel
  icases (BigSepM.bigSepM_lookup_acc hM).1 $$ Hm with ⟨Hent, Hback⟩
  iunfold ltOwnEnt at Hent
  icases Hent with ⟨Hg, Hor⟩
  icases Hor with (%Hown | He)
  · imod (fupd_mask_subseteq hsub) with Hcl
    ihave HL' := aupd_aacc $$ HL
    unfold atomic_acc
    isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down] at HL'
    imod HL' with ⟨%st0, Hb0, HL'⟩
    ihave %Hst := ltBase_agree γ st st0 $$ [Hb Hb0]
    · iframe Hb Hb0
    subst Hst
    icases HL' with ⟨-, HL'⟩
    have hst : st0 i.Key' = v := Hown.2.2
    imod HL' $$ %(cachedOut v) %st0 [Hb0] with HΦ
    · iframe Hb0
      ipureintro
      rw [← hst]
      exact baseStep_cached st0 i hk0 (Htie'.2.1 i.Key' hin.1).2.2
    imod Hcl with -
    imod Hclose $$ [Hσ Hb Ha Hback Hg] with -
    · inext
      unfold ltNodeBody
      iexists σ, st0
      iframe Hσ Hb
      isplitr
      · ipureintro; exact Htie'
      · unfold ltOwn
        iexists M
        iframe Ha
        iapply Hback
        unfold ltOwnEnt
        iframe Hg
        ileft
        ipureintro
        exact Hown
    imodintro
    iframe Ht Hel HΦ
  · iunfold expiryEvK at He
    ihave #Hrt := He $$ %(lease.xS3.intro hS3) %X Hv
    imod (clockTieInv_lb Γ.kv (⊤ \ ↑ltNodeN) clockTieN_ltNodeN τ X) $$ Htie Ht Hrt with ⟨-, %hX⟩
    exfalso
    exact (Rat.not_le.2 hτ) hX

end defs

end leasetiming
end EtcdGrove
end Perennial
