/- Lean-first (no Rocq counterpart).

# The store's start (k8s-dist K12b-19, S8)

What `k8s_start` needs for the store beyond the seed phase (`SeedPhase.lean`): the seed puts' facts
(`seedAU`'s arguments at `fA := kvOpStep (seedOp kA)`, `fB := kvOpStep (seedOp kB)`, the prefix `regP`,
`okS := fun _ => True`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.SeedPhase
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.StoreInv
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.StoreFire
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Seed
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.KVOpStepRev

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode k8s
open github_com.anishathalye.porcupine github_com.anishathalye.porcupine.Theory
open github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 (Input Output Obj item)
open go_etcd_io.etcd.server.v3.etcdserver etcd_dist k8s_etcd3

section pure
variable [GooseExts]

/-- **A seed put is local to `regP`** (`pfxLocal_putKey` at its key `mkeyL k`). -/
theorem seedOp_local (k : GoString) : PfxLocal regP (kvOpStep (seedOp k)) :=
  pfxLocal_putKey regP (mkeyL k) (v0 k) (regP_mkeyL k)

/-- A local update's changes extend the state's. -/
theorem pfxLocal_changes_prefix {p : GoString} {f : KVState → KVState} (hf : PfxLocal p f)
    (σ : KVState) : σ.changes <+: (f σ).changes := by
  obtain ⟨-, -, new, hn, -⟩ := hf.2 σ
  exact ⟨new, hn.symm⟩

/-- A seed put's changes extend the state's. -/
theorem seedOp_changes_prefix (k : GoString) (σ : KVState) :
    σ.changes <+: (kvOpStep (seedOp k) σ).changes :=
  pfxLocal_changes_prefix (seedOp_local k) σ

/-- A seed put raises the revision by at most one. -/
theorem seedOp_rev_le (k : GoString) (σ : KVState) : (kvOpStep (seedOp k) σ).rev ≤ σ.rev + 1 :=
  etcd_authlease.kvOpStep_rev_le_succ _ σ

/-- `seedAU`'s `hf` at seed `A` or `B`. -/
theorem seedOp_local_if (b : Bool) :
    PfxLocal regP (if b then kvOpStep (seedOp kA) else kvOpStep (seedOp kB)) := by
  cases b <;> exact seedOp_local _

/-- `seedAU`'s `h1` at seed `A` or `B`. -/
theorem seedOp_rev_le_if (b : Bool) (σ : KVState) :
    ((if b then kvOpStep (seedOp kA) else kvOpStep (seedOp kB)) σ).rev ≤ σ.rev + 1 := by
  cases b <;> exact seedOp_rev_le _ σ

/-- `seedAU`'s `hok` at `okS := fun _ => True`. -/
theorem seedOp_ok_if (b : Bool) :
    ∀ σ new, ((if b then kvOpStep (seedOp kA) else kvOpStep (seedOp kB)) σ).changes = σ.changes ++ new →
      ∀ cs ∈ new, ∀ c ∈ cs, (fun _ : mvcc.Change => True) c :=
  fun _ _ _ _ _ _ _ => trivial

end pure

section ghost
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]
variable [go_etcd_io.etcd.client.v3.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- **`kInvD`'s allocation, the ghost half** (D4): from regP's owner half at the seeded state `σl`, a lower
bound of `σl`'s changes in the share's history, the store's history at `σl`, and the pure facts at `σl` (the
relation at the model's initial state, `KHistID`'s parts, the revision room), the store's invariant on the
shared KV and lintest's initial state (for `pendD_alloc`). -/
theorem kInvD_alloc_of (c : StoreCfg GF DObj) (g0 : HSt) (γs γsh : GName) (σ₀ σl : KVState) (E : CoPset)
    (hext : KVExt σ₀ σl) (hok : KOkD c g0 (fInit g0) σl (∅ : GMap Nat Input) 0)
    (hh : σl.compacted = 0 ∧ OneChangeP σl ∧ 1 ≤ σl.rev) (hb : σ₀.rev + receiptBound GF ≤ 2 ^ 61) :
    ghostVar (GF := GF) γs (1 : Qp).half (pfxVH regP σl) ∗ monoListLbOwn γsh σl.changes ∗ shistOwn c σl ⊢
      |={E}=> ∃ γ : KNames, kInvD γ c g0 γs γsh σ₀ ∗ kStateD γ g0 (fInit g0) := by
  iintro ⟨Hs, #Hlb, Hsh⟩
  imod ghostVar_alloc (GF := GF) ([] : List OpV) with ⟨%γh, Hh⟩
  imod ghost_map_alloc_empty (GF := GF) (K := Nat) (V := Input) with ⟨%γp, Hp⟩
  imod ghost_map_alloc_empty (GF := GF) (K := Nat) (V := KVState) with ⟨%γr, Hr⟩
  imod ghost_map_insert_persist σl.rev σl rfl $$ Hr with ⟨Hr, #He⟩
  imod (mono_list_own_alloc (GF := GF) σl.changes) with ⟨%γch, Hch, -⟩
  icases (ghostVar_split_half γh 1 ([] : List OpV)).1 $$ Hh with ⟨Hh1, Hh2⟩
  imod inv_alloc drvDInvN E (kInvDBody (GF := GF) ⟨γh, γp, γr, γch, σl.base⟩ c g0 γs γsh σ₀)
    $$ [Hh1 Hs Hp Hr Hch Hsh] with #Hinv
  · inext
    iunfold kInvDBody
    iexists (pfxVH regP σl)
    iframe Hs
    iunfold kInvDV
    iexists σl
    isplit
    · ipureintro; rfl
    iframe Hlb
    iunfold kInvDW
    iexists [], fInit g0, ∅, 0
    iframe Hh1 Hp Hsh
    isplitl [Hr Hch]
    · iunfold revOwnD
      iexists _
      iframe He Hr Hch
      ipureintro
      refine ⟨⟨GMap.lookup_insert _ _ _, fun n hn => by
        rw [GMap.lookup_insert_ne _ _ (by omega)]; rfl, fun n s hs => ?_⟩,
        ⟨hh.1, rfl, hh.2.1, hh.2.2⟩⟩
      by_cases e : σl.rev = n
      · subst e; rw [GMap.lookup_insert] at hs; cases hs; exact kvExt_refl _
      · rw [GMap.lookup_insert_ne _ _ e] at hs; cases hs
    · ipureintro; exact ⟨hext, rfl, hok⟩
  imodintro
  iexists ⟨γh, γp, γr, γch, σl.base⟩
  iunfold kInvD
  iframe Hinv
  isplitr
  · ipureintro; exact hb
  iunfold kStateD
  iexists []
  iframe Hh2
  ipureintro; rfl

end ghost

end k8s_dist
end EtcdGrove
end Perennial

end
