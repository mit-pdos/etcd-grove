/- Lean-first (no Rocq counterpart).
# `k8s/dist`: the start's parts (K12 S8, `notes/k8s-dist-k12-scope.md`, "K12b-24")

Helper lemmas of `k8s_start` (`Start.lean`), each one allocation step of the shared KV's start:

- `pfx3_apart`, `pfx3_alloc`: the three prefixes `regP` (the store's, no discipline), `cwP` (the compactor
  writer's, `okW`) and `cmpP` (the compactors', `okC`), by `kvPfxP_alloc` at the boot state;
- `cmpShares_alloc`: from `cwP`'s and `cmpP`'s, the compactor machines' persistent shares (`writerShare`,
  `cmpShare`), by `winvD_alloc` and `cinvD_alloc`.
-/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.CmpInv
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.InvP
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.StoreOrchStart
@[expose] public section
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver k8s
open k8s_compactor etcd_dist mvcc linkv
open k8s_etcd3 (regP)

/-- The start's three prefixes, none a prefix of another. -/
theorem pfx3_apart : ∀ (i j : Nat) (a b : GoString), i ≠ j →
    [regP, cwP, cmpP][i]? = some a → [regP, cwP, cmpP][j]? = some b → ¬ a <+: b := by
  intro i j a b hij ha hb
  match i, j, ha, hb with
  | 0, 0, _, _ => exact absurd rfl hij
  | 1, 1, _, _ => exact absurd rfl hij
  | 2, 2, _, _ => exact absurd rfl hij
  | 0, 1, ha, hb | 0, 2, ha, hb | 1, 0, ha, hb | 1, 2, ha, hb | 2, 0, ha, hb | 2, 1, ha, hb =>
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at ha hb
    subst ha hb
    simp only [regP, cwP, cmpP, compactRevKey]
    decide
  | i + 3, _, ha, _ => simp at ha
  | _, j + 3, _, hb => simp at hb

/-- The start's disciplines: none at `regP`, `okW` at `cwP`, `okC` at `cmpP`. -/
def pfx3Ok (p : GoString) : mvcc.Change → Prop :=
  if p = cwP then okW else if p = cmpP then okC else fun _ => True

section parts
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The three prefixes at the start** (`kvPfxP_alloc` over `[regP, cwP, cmpP]`): the history's name `γh` with a
lower bound of the start's changes, and per prefix its share and the owner's half at `pfxV0`. -/
theorem pfx3_alloc (γk : KVNames) (σ₀ : KVState) (h0 : σ₀.kvs = []) (hc0 : σ₀.changes = [[]]) (E : CoPset) :
    etcdKV (GF := GF) γk σ₀ ={E}=∗ ∃ (γh γr γw γc : GName), monoListLbOwn γh σ₀.changes ∗
      (kvPfxHP γk regP γr (fun _ => True) γh σ₀ ∗ ghostVar γr (1 : Qp).half pfxV0) ∗
      (kvPfxHP γk cwP γw okW γh σ₀ ∗ ghostVar γw (1 : Qp).half pfxV0) ∗
      (kvPfxHP γk cmpP γc okC γh σ₀ ∗ ghostVar γc (1 : Qp).half pfxV0) := by
  iintro Hkv
  imod (kvPfxP_alloc (GF := GF) γk σ₀ h0 (fun cs h => by rw [hc0] at h; simpa using h)
      [regP, cwP, cmpP] pfx3_apart pfx3Ok E) $$ Hkv with ⟨%γh, %γs, %hl, #Hlb, H⟩
  rcases γs with _ | ⟨g1, _ | ⟨g2, _ | ⟨g3, _ | ⟨g4, γs⟩⟩⟩⟩ <;> try (simp at hl; done)
  simp only [List.zip_cons_cons, List.zip_nil_right]
  icases BigSepL.bigSepL_cons.1 $$ H with ⟨⟨H1, G1⟩, H⟩
  icases BigSepL.bigSepL_cons.1 $$ H with ⟨⟨H2, G2⟩, H⟩
  icases BigSepL.bigSepL_cons.1 $$ H with ⟨⟨H3, G3⟩, -⟩
  have e1 : pfx3Ok regP = fun _ => True := by
    unfold pfx3Ok; rw [if_neg (by simp only [regP, cwP]; decide), if_neg (by simp only [regP, cmpP, compactRevKey]; decide)]
  have e2 : pfx3Ok cwP = okW := by unfold pfx3Ok; rw [if_pos rfl]
  have e3 : pfx3Ok cmpP = okC := by
    unfold pfx3Ok; rw [if_neg (by simp only [cwP, cmpP, compactRevKey]; decide), if_pos rfl]
  rw [e1, e2, e3]
  simp only
  rw [← change_countable_eq]
  imodintro
  iexists γh, g1, g2, g3
  iframe Hlb H1 G1 H2 G2 H3 G3

/-- **The compactor machines' shares at the start**: the writer's (`cwP`, by `winvD_alloc`) and the compactors'
(`cmpP`, by `cinvD_alloc`), both persistent. -/
theorem cmpShares_alloc (γk : KVNames) (γh γw γc : GName) (σ₀ : KVState) (hrev : 1 ≤ σ₀.rev) (E : CoPset) :
    monoListLbOwn (GF := GF) γh σ₀.changes ∗
      (kvPfxHP γk cwP γw okW γh σ₀ ∗ ghostVar γw (1 : Qp).half pfxV0) ∗
      (kvPfxHP γk cmpP γc okC γh σ₀ ∗ ghostVar γc (1 : Qp).half pfxV0) ⊢
    |={E}=> (∃ γ, writerShare γk γ) ∗ ∃ γ, cmpShare γk γ := by
  rw [← change_countable_eq]
  iintro ⟨#Hlb, ⟨#Hw, Gw⟩, ⟨#Hc, Gc⟩⟩
  ihave Hw2 := winvD_alloc γw γh σ₀ E $$ Gw
  imod Hw2 with Hwi
  ihave Hc2 := cinvD_alloc γk γc γh σ₀ E $$ Gc
  imod Hc2 with ⟨%seen, #Hci⟩
  imodintro
  isplitl [Hwi]
  · iexists ⟨γw, γh, σ₀⟩
    iunfold writerShare
    iframe Hw Hwi Hlb
  · iexists ⟨seen, γc, γh, σ₀⟩
    iunfold cmpShare
    iframe Hc Hci Hlb
    ipureintro; exact hrev

end parts

end k8s_dist
end EtcdGrove
end Perennial
