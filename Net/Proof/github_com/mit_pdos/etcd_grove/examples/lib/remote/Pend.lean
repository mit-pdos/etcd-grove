/-
# remote: node 0's pending writes (`notes/remote-port-plan.md`, §4)

Node 0 (`Run`) checks the history against the pending-writes model `linkv.pSeq R.B` (through the
instance's decoding of porcupine's operations: `S.M`, `PendDec`), as txnlin does
(`Proof/.../etcd/txnlin/Inv.lean`, without revisions): a write whose outcome is unknown is
committed as pending, and may take effect later, at most once, or never.

- **The invariant** `pendCtx R γ` (at `pendCtxN`, in `pendN`, global: allocated at the deployment's start, so that
  every node may use it): lintest's `libState` is half of a ghost variable `γ.s` holding the model
  state `S` (`pendLib`); the invariant holds the other half, the far side's base state
  `R.sysState st`, and the authority of the **pending writes** `M` (a ghost map at `γ.p` of model
  inputs, `pendTok`: a write committed as pending whose update has not fired). `PendOk`: some
  configuration of `S` is `st` with exactly `M`'s writes pending, `S` is closed under late effects,
  and `M`'s keys are below `nx`.
- **The updates** (`pend_choice`): given lintest's linearization point for the input `iv i`
  (`linAU`, the atomic triple's update) and a later credit, node 0's `apply` makes `Do`'s choice:
  * an answer will come (`known`), with bytes `bs` (`Do`'s second prophecy). The far side's `lin`
    commits the state step only, and its answer comes after (`ansFor`, 2026-12-06), so the commit
    chooses the answer: the one `bs` decodes to (`hinj`), if it is valid at the commit's state. A
    commit invariant at `readN` holds lintest's update and a credit until it commits, then records
    the output (persistently, `dghostVar`) with the continuation; the slot's `Φb o := (encOut (ov o) =
    bs → recorded o)`, and at `Do`'s return the answered output, whose bytes are `bs`, takes the
    continuation out (a token). For a write, the update `lin R i Φb` fires once (a token `γf`); when
    the far side opens it, it opens the invariants and hands over `sysState st`; an abort closes them
    unchanged; the commit commits lintest's update with `(i, ok o)` at the step (`pendOk_ok`,
    `pend_commit_core`) if `o` with the bytes `bs` is valid at `st`, and otherwise with the unknown
    output, as a pending write that takes effect at once (`pend_commit_errW`; the answer that comes
    then would have the bytes `bs` and be valid at `st`: impossible, `ansFor_none`). For a read, a
    persistent update (the far side may fire it several times), which commits at the first firing at
    whose state the answer with the bytes `bs` is valid;
  * no answer will: lintest's update commits at once with `unk i`: as pending for a write
    (`pendOk_errW`, minting the write's token), as nothing for a read (`pendOk_errR`); the
    continuation is `Ψ`, and the update with no result fires the pending write (`pend_fire`,
    `pendOk_fire`) or, for a read, changes nothing (`readNoop`).
- `readNoop`: a read's update with no result, persistently (a read changes nothing).
-/
module

public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.lib.remote.Defs
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.lintest.Defs
public import Proof.github_com.anishathalye.porcupine.Defs
public import Perennial.Ghost.GhostVar
public import Perennial.Ghost.DGhostVar

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open github_com.anishathalye.porcupine github_com.anishathalye.porcupine.Theory

namespace github_com.mit_pdos.etcd_grove.examples.lib.remote

open EtcdGrove

/-! ## Pure part -/

section pure
variable {St I O : Type} [DecidableEq I]

/-- The pending writes (in some order). -/
def pendIns (M : GMap Nat I) : List I := M.toList.map Prod.snd

theorem pendIns_insert (M : GMap Nat I) (n : Nat) (i : I) (h : M !! n = none) :
    (pendIns (GMap.insert n i M)).Perm (i :: pendIns M) := by
  unfold pendIns
  have hp := Iris.Std.LawfulFiniteMap.toList_insert (M := GMap Nat) (m := M) (k := n) (v := i) h
  exact hp.map Prod.snd

theorem pendIns_delete (M : GMap Nat I) (n : Nat) (i : I) (h : M !! n = some i) :
    (pendIns M).Perm (i :: pendIns (GMap.delete n M)) := by
  unfold pendIns
  have hp := Iris.Std.LawfulFiniteMap.toList_delete (M := GMap Nat) (m := M) (k := n) (v := i) h
  exact hp.map Prod.snd

/-- **The invariant's relation** (see the file header). -/
structure PendOk (B : linkv.PendSpec St I O) (S : linkv.PSet St I) (st : St) (M : GMap Nat I)
    (nx : Nat) : Prop where
  closed : linkv.PSet.Closed B S
  fresh : ∀ n, nx ≤ n → M !! n = none
  cfg : ∃ c, S c ∧ c.st = st ∧ (pendIns M).Perm c.pend

variable {B : linkv.PendSpec St I O}

theorem pendOk_init : PendOk B (linkv.pInit B) B.init (∅ : GMap Nat I) 0 :=
  ⟨linkv.pInit_closed, fun _ _ => rfl, ⟨⟨B.init, []⟩, rfl, rfl, by simp [pendIns]⟩⟩

/-- **A late effect**: the pending write `n ↦ i` takes effect, the model state unchanged. -/
theorem pendOk_fire {S : linkv.PSet St I} {st : St} {M : GMap Nat I} {nx : Nat}
    (H : PendOk B S st M nx) (n : Nat) (i : I) (hn : M !! n = some i) :
    PendOk B S (B.step i st).1 (GMap.delete n M) nx := by
  obtain ⟨c, hc, hst, hp⟩ := H.cfg
  have hd := pendIns_delete M n i hn
  have hmem : i ∈ c.pend := hp.subset (hd.symm.subset List.mem_cons_self)
  refine ⟨H.closed, ?_, ⟨_, H.closed.apply hc hmem, by rw [hst], ?_⟩⟩
  · intro m hm
    show (GMap.delete n M) !! m = none
    by_cases e : n = m
    · subst e; exact GMap.lookup_delete _ _
    · rw [GMap.lookup_delete_ne _ e]; exact H.fresh m hm
  · refine List.Perm.cons_inv ((hd.symm.trans hp).trans ?_)
    exact List.perm_cons_erase hmem

/-- `run` of a history extended by one operation. -/
theorem run_snoc {σ α : Type} (M : SeqModel σ α) (s0 : σ) (h : List α) (S S' : σ) (a : α)
    (h1 : run M s0 h = some S) (h2 : M.step S a = some S') : run M s0 (h ++ [a]) = some S' := by
  induction h generalizing s0 with
  | nil =>
    simp only [run] at h1
    cases h1
    simp only [List.nil_append, run, h2]
  | cons b l ih =>
    simp only [run] at h1
    simp only [List.cons_append, run]
    cases hb : M.step s0 b with
    | none => rw [hb] at h1; cases h1
    | some s1 => rw [hb] at h1; exact ih s1 h1

end pure

/-! ## The model on porcupine's operations -/

section dec
variable [GooseExts]
variable {GF : BundledGFunctors}
variable {St J I O : Type} [DecidableEq J]

/-- **How node 0's model reads the store's operations** (owned values, lintest's model family
`LinFam`): lintest checks against the family `F`, linearizing against its model `F.M` on decodings;
`dec i a` is the decoding committed for an operation on the input `i` answered `a` (an output
`.ok o`, or unknown `.err`). `F.M` steps as the pending-writes model of `R.B` (on the model inputs
`R.mi i`), **at every configuration `c` of a state `s` the far side may hold** (`R.good c.st`): an
answered operation, `o` the step's output from `c`, steps `s` to a closed state holding the stepped
configuration (`ok`); an unknown one to a closed state holding `c` with `mi i` pending, for a write
(`errW`), or `c`, for a read (`errR`). An operation's Go values, `x` describing `i` and `v` the
answer the dialer decoded (an output's, `R.ovRcv v o`, or the unknown one's, `R.unkRcv i v`), have the
decoding's `F.dOk` (`dOk_ok`, `dOk_err`). (Only where the
invariant's configuration is: `notes/specs-only/ledger.md`, 2026-11-25, "`remote.PendDec` ... cannot
describe txnlin's model".) A fixed-value store gets it from `PendDecV` at the constant family
(`PendDecV.toF`). -/
structure PendDec (R : RBase GF St J I O) (F : lintest.LinFam GF (linkv.PSet St J))
    (dec : I → linkv.Ans O → F.D) : Prop where
  init : F.M.init = linkv.pInit R.B
  ok : ∀ (s : linkv.PSet St J) (c : linkv.PCfg St J) (i : I) (o : O), s c → R.good c.st →
    R.ansOk (R.mi i) c.st o →
    ∃ s', F.M.step s (dec i (.ok o)) = some s' ∧
      s' ⟨(R.B.step (R.mi i) c.st).1, c.pend⟩ ∧ linkv.PSet.Closed R.B s'
  errW : ∀ (s : linkv.PSet St J) (c : linkv.PCfg St J) (i : I), s c → R.good c.st →
    R.B.isWrite (R.mi i) = true →
    ∃ s', F.M.step s (dec i .err) = some s' ∧ s' ⟨c.st, R.mi i :: c.pend⟩ ∧
      linkv.PSet.Closed R.B s'
  errR : ∀ (s : linkv.PSet St J) (c : linkv.PCfg St J) (i : I), s c → R.good c.st →
    R.B.isWrite (R.mi i) = false →
    ∃ s', F.M.step s (dec i .err) = some s' ∧ s' c ∧ linkv.PSet.Closed R.B s'
  dOk_ok : ∀ (x v : GoInterface) (i : I) (o : O), R.ivAt x i ∗ R.ovRcv v o ⊢ F.dOk x v (dec i (.ok o))
  dOk_err : ∀ (x v : GoInterface) (i : I), R.ivAt x i ∗ R.unkRcv i v ⊢ F.dOk x v (dec i .err)
  noObs : ∀ j, R.B.isObs j = false

/-- A fixed-value store's decodings: its operations' Go values. -/
def RVals.dec (R : RVals GF St J I O) (i : I) : linkv.Ans O → OpV
  | .ok o => (R.iv i, R.ov o)
  | .err => (R.iv i, R.unk i)

/-- **A fixed-value store's `PendDec`** (over its values, at one model `S`): porcupine's `S` steps as
the pending-writes model of `R.B` on the operations `R`'s Go values make, at every configuration the
far side may hold (`ok`, `errW`, `errR` as `PendDec`'s), and porcupine's `Step` may be applied to
them (`ioOk`). It gives `PendDec R.toR` at the constant family (`PendDecV.toF`).
**A twin**, kept for the pure users' existing proofs: to be retired when those proofs move to
the owned forms (coordinator-E, #84 7454673676). -/
structure PendDecV (R : RVals GF St J I O) (S : ModelSpec GF (linkv.PSet St J)) : Prop where
  init : S.M.init = linkv.pInit R.B
  ok : ∀ (s : linkv.PSet St J) (c : linkv.PCfg St J) (i : I), s c → R.good c.st →
    ∃ s', S.M.step s (R.iv i, R.ov (R.B.step (R.mi i) c.st).2) = some s' ∧
      s' ⟨(R.B.step (R.mi i) c.st).1, c.pend⟩ ∧ linkv.PSet.Closed R.B s'
  errW : ∀ (s : linkv.PSet St J) (c : linkv.PCfg St J) (i : I), s c → R.good c.st →
    R.B.isWrite (R.mi i) = true →
    ∃ s', S.M.step s (R.iv i, R.unk i) = some s' ∧ s' ⟨c.st, R.mi i :: c.pend⟩ ∧
      linkv.PSet.Closed R.B s'
  errR : ∀ (s : linkv.PSet St J) (c : linkv.PCfg St J) (i : I), s c → R.good c.st →
    R.B.isWrite (R.mi i) = false →
    ∃ s', S.M.step s (R.iv i, R.unk i) = some s' ∧ s' c ∧ linkv.PSet.Closed R.B s'
  ioOk_ok : ∀ i o, ⊢ S.ioOk (R.iv i) (R.ov o)
  ioOk_err : ∀ i, ⊢ S.ioOk (R.iv i) (R.unk i)
  noObs : ∀ j, R.B.isObs j = false

/-- `PendDecV` for a store whose model input is its wire input (`R.mi i = i`), in the form of a
function equality: porcupine's `S` steps an answered operation `(iv i, ov o)` exactly as `pSeq R.B`
steps `(i, ok o)`, an unknown one as `(i, err)`, at every state (`PendDecV.ofTotal`). -/
structure PendDecTotal [DecidableEq I] (R : RVals GF St I I O) (S : ModelSpec GF (linkv.PSet St I)) : Prop where
  init : S.M.init = linkv.pInit R.B
  ok : ∀ s i o, S.M.step s (R.iv i, R.ov o) = (linkv.pSeq R.B).step s (i, .ok o)
  err : ∀ s i, S.M.step s (R.iv i, R.unk i) = (linkv.pSeq R.B).step s (i, .err)
  ioOk_ok : ∀ i o, ⊢ S.ioOk (R.iv i) (R.ov o)
  ioOk_err : ∀ i, ⊢ S.ioOk (R.iv i) (R.unk i)
  noObs : ∀ i, R.B.isObs i = false

/-- The total form gives `PendDecV` (the counter's and dsverify's stores). -/
theorem PendDecV.ofTotal [DecidableEq I] {R : RVals GF St I I O} {S : ModelSpec GF (linkv.PSet St I)}
    (hmi : ∀ i, R.mi i = i) (h : PendDecTotal R S) : PendDecV R S where
  init := h.init
  ok s c i hc _ := by
    rw [hmi i, h.ok]
    obtain ⟨S', hS', hc'⟩ := linkv.pSeq_ok (P := R.B) hc i (h.noObs i)
    exact ⟨S', hS', hc', linkv.pSeq_step_closed hS'⟩
  errW s c i hc _ hw := by
    rw [hmi i] at hw ⊢
    rw [h.err]
    obtain ⟨S', hS', hc'⟩ := linkv.pSeq_errW_pending (P := R.B) hc i hw (h.noObs i)
    exact ⟨S', hS', hc', linkv.pSeq_step_closed hS'⟩
  errR s c i hc _ hw := by
    rw [hmi i] at hw
    rw [h.err]
    obtain ⟨S', hS', hc'⟩ := linkv.pSeq_errR (P := R.B) hc i hw (h.noObs i)
    exact ⟨S', hS', hc', linkv.pSeq_step_closed hS'⟩
  ioOk_ok := h.ioOk_ok
  ioOk_err := h.ioOk_err
  noObs := h.noObs

/-- The far side's state keeps its guard (`RBase.sysState_good`). -/
theorem sysState_keep (R : RBase GF St J I O) (st : St) :
    R.sysState st ⊢ iprop(R.sysState st ∗ ⌜R.good st⌝) :=
  (BI.and_intro .rfl (R.sysState_good st)).trans BI.persistent_and_sep_mp

variable {R : RBase GF St J I O} {F : lintest.LinFam GF (linkv.PSet St J)} {dec : I → linkv.Ans O → F.D}

/-- An operation answered at the real configuration: the state stepped. -/
theorem PendDec.pendOk_ok (hS : PendDec R F dec) {s : linkv.PSet St J} {st : St} {M : GMap Nat J}
    {nx : Nat} (H : PendOk R.B s st M nx) (hg : R.good st) (i : I) (o : O)
    (ha : R.ansOk (R.mi i) st o) :
    ∃ s', F.M.step s (dec i (.ok o)) = some s' ∧
      PendOk R.B s' (R.B.step (R.mi i) st).1 M nx := by
  obtain ⟨c, hc, hst, hp⟩ := H.cfg
  subst hst
  obtain ⟨s', h1, h2, h3⟩ := hS.ok s c i o hc hg ha
  exact ⟨s', h1, h3, H.fresh, ⟨_, h2, rfl, hp⟩⟩

/-- A write committed as pending, its token minted at `nx`. -/
theorem PendDec.pendOk_errW (hS : PendDec R F dec) {s : linkv.PSet St J} {st : St} {M : GMap Nat J}
    {nx : Nat} (H : PendOk R.B s st M nx) (hg : R.good st) (i : I)
    (hw : R.B.isWrite (R.mi i) = true) :
    ∃ s', F.M.step s (dec i .err) = some s' ∧
      PendOk R.B s' st (GMap.insert nx (R.mi i) M) (nx + 1) := by
  obtain ⟨c, hc, hst, hp⟩ := H.cfg
  subst hst
  obtain ⟨s', h1, h2, h3⟩ := hS.errW s c i hc hg hw
  refine ⟨s', h1, h3, ?_, ⟨_, h2, rfl, ?_⟩⟩
  · intro n hn
    show (GMap.insert nx (R.mi i) M) !! n = none
    rw [GMap.lookup_insert_ne _ _ (by omega)]
    exact H.fresh n (by omega)
  · exact (pendIns_insert M nx (R.mi i) (H.fresh nx (Nat.le_refl _))).trans (hp.cons _)

/-- A read committed with no answer. -/
theorem PendDec.pendOk_errR (hS : PendDec R F dec) {s : linkv.PSet St J} {st : St} {M : GMap Nat J}
    {nx : Nat} (H : PendOk R.B s st M nx) (hg : R.good st) (i : I)
    (hw : R.B.isWrite (R.mi i) = false) :
    ∃ s', F.M.step s (dec i .err) = some s' ∧ PendOk R.B s' st M nx := by
  obtain ⟨c, hc, hst, hp⟩ := H.cfg
  subst hst
  obtain ⟨s', h1, h2, h3⟩ := hS.errR s c i hc hg hw
  exact ⟨s', h1, h3, H.fresh, ⟨c, h2, rfl, hp⟩⟩

end dec

section fam
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors}
variable {St J I O : Type} [DecidableEq J]

/-- **The fixed-value instance's `PendDec`**: at the constant family, decoding each operation as its
values. -/
theorem PendDecV.toF {R : RVals GF St J I O} {S : ModelSpec GF (linkv.PSet St J)}
    (h : PendDecV R S) : PendDec R.toR (lintest.LinFam.const S) R.dec where
  init := h.init
  ok s c i o hc hg ha := by
    obtain rfl : o = (R.B.step (R.mi i) c.st).2 := ha
    exact h.ok s c i hc hg
  errW := h.errW
  errR := h.errR
  dOk_ok x v i o := by
    simp only [RWire.ofValues, RVals.dec]
    iintro ⟨%hx, %hv⟩
    subst hx hv
    isplitr
    · ipureintro; intro _; rfl
    · iapply (h.ioOk_ok i o)
  dOk_err x v i := by
    simp only [RWire.ofValues, RVals.dec]
    iintro ⟨%hx, %hv⟩
    subst hx hv
    isplitr
    · ipureintro; intro _; rfl
    · iapply (h.ioOk_err i)
  noObs := h.noObs

/-- **A model is its constant family** (`lintest.LinFam.const`): a store checked against one model
`S` writes `pendCtx R S γ`, `pendLib S γ s` as before. -/
instance coeModelFam {σ : Type} : Coe (ModelSpec GF σ) (lintest.LinFam GF σ) := ⟨lintest.LinFam.const⟩

end fam


/-! ## The ghost state and the invariant -/

/-- Node 0's ghost names: the model state's variable, the pending writes' map. -/
structure PendNames where
  s : GName
  p : GName

def pendN : Namespace := remoteN.@"pend"
/-- The invariant `pendCtx`'s namespace, and the read commits' (`pend_choice`), both in `pendN`:
lintest's update is over the mask `R.Eop ∪ pendN`, so it may be fired with both open. -/
def pendCtxN : Namespace := pendN.@"ctx"
def readN : Namespace := pendN.@"read"

theorem pendCtxN_sub (E : CoPset) (h : (↑pendN : CoPset) ⊆ E) : (↑pendCtxN : CoPset) ⊆ E :=
  fun p hp => h p (nclose_subseteq pendN "ctx" p hp)

theorem readN_sub (E : CoPset) (h : (↑pendN : CoPset) ⊆ E) :
    (↑readN : CoPset) ⊆ E \ ↑pendCtxN := by
  intro p hp
  rw [Std.LawfulSet.mem_diff]
  exact ⟨h p (nclose_subseteq pendN "read" p hp), fun h' =>
    (mask_ndot_ne' pendN "read" "ctx" (by decide) p hp |> (Std.LawfulSet.mem_diff).1).2 h'⟩

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF]

include Gg

attribute [local instance] GooseGlobalGS.gooseInvGS

variable {St J I O : Type} [DecidableEq J] [Pos.Countable I] [Pos.Countable J] [Pos.Countable O]
variable (R : RBase GF St J I O)

/-- lintest's `libState`: half of the history's variable (the decodings committed), the model state
`run` of the family's model `F.M` reaches from it (a ghost variable needs a countable type, which a
model state, a set of configurations, is not). -/
def pendLib (F : lintest.LinFam GF (linkv.PSet St J)) (γ : PendNames) (s : linkv.PSet St J) : IProp GF :=
  iprop(∃ h : List F.D, ghostVar γ.s (1 : Qp).half h ∗ ⌜run F.M F.M.init h = some s⌝)

/-- **A pending write's token** (exclusive): the write `i` committed as pending under `n`. -/
def pendTok (γ : PendNames) (n : Nat) (j : J) : IProp GF := ghostMapElem γ.p n (DFrac.own 1) j

/-- The invariant's contents (see the file header). -/
def pendBody (F : lintest.LinFam GF (linkv.PSet St J)) (γ : PendNames) : IProp GF :=
  iprop(∃ (h : List F.D) (s : linkv.PSet St J) (st : St) (M : GMap Nat J) (nx : Nat),
    ghostVar γ.s (1 : Qp).half h ∗ R.sysState st ∗ ghostMapAuth γ.p 1 M ∗
    ⌜run F.M F.M.init h = some s ∧ PendOk R.B s st M nx⌝)

/-- The invariant (persistent). -/
def pendCtx (F : lintest.LinFam GF (linkv.PSet St J)) (γ : PendNames) : IProp GF :=
  inv pendCtxN (pendBody R F γ)

instance pendCtx_persistent F γ : Persistent (pendCtx R F γ) := by unfold pendCtx; infer_instance

/-- lintest's linearization point (its atomic triple's update, the `▷` stripped), over `pendLib`,
with mask `Eapp`: committing a decoding `d` the family's model steps gives `K d`. -/
def linAU (F : lintest.LinFam GF (linkv.PSet St J)) (γ : PendNames) (Eapp : CoPset)
    (K : F.D → IProp GF) : IProp GF :=
  iprop(|={⊤ \ Eapp, ∅}=> ∃ s, pendLib F γ s ∗ ∀ s' d,
    (pendLib F γ s' ∗ ⌜F.M.step s d = some s'⌝) -∗ |={∅, ⊤ \ Eapp}=> K d)

end defs

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF]

include Gg

attribute [local instance] GooseGlobalGS.gooseInvGS

variable [π : NetProtoGS]
variable {St J I O : Type} [DecidableEq J] [Pos.Countable I] [Pos.Countable J] [Pos.Countable O]
variable (R : RBase GF St J I O) [hT : ∀ st, Timeless (R.sysState st)]

include hT in
instance pendBody_timeless (F : lintest.LinFam GF (linkv.PSet St J)) (γ : PendNames) :
    Timeless (pendBody (Gg := Gg) R F γ) := by
  unfold pendBody; infer_instance

/-- The invariant at the deployment's start: the model's initial state, nothing pending. -/
theorem pend_allocF (E : CoPset) (F : lintest.LinFam GF (linkv.PSet St J))
    (hinit : F.M.init = linkv.pInit R.B) :
    ⊢ R.sysState R.B.init ={E}=∗ ∃ γ, pendCtx (Gg := Gg) R F γ ∗ pendLib (Gg := Gg) F γ F.M.init := by
  iintro Hs
  imod ghostVar_alloc (GF := GF) ([] : List F.D) with ⟨%γs, Hv⟩
  icases (ghostVar_split_half γs 1 ([] : List F.D)).mp $$ Hv with ⟨Hv1, Hv2⟩
  imod ghost_map_alloc_empty (GF := GF) (K := Nat) (V := J) with ⟨%γp, Hm⟩
  imod inv_alloc pendCtxN E (pendBody (Gg := Gg) R F ⟨γs, γp⟩) $$ [Hv1 Hs Hm] with #Hinv
  · inext
    unfold pendBody
    iexists [], linkv.pInit R.B, R.B.init, ∅, 0
    iframe Hv1 Hs Hm
    ipureintro; exact ⟨by rw [hinit]; rfl, pendOk_init⟩
  imodintro
  iexists ⟨γs, γp⟩
  unfold pendCtx pendLib
  iframe Hinv
  iexists []
  iframe Hv2
  ipureintro; rfl

/-- `pend_allocF` at one model `S` (its constant family). -/
theorem pend_alloc (E : CoPset) (S : ModelSpec GF (linkv.PSet St J))
    (hinit : S.M.init = linkv.pInit R.B) :
    ⊢ R.sysState R.B.init ={E}=∗ ∃ γ, pendCtx (Gg := Gg) R (lintest.LinFam.const S) γ ∗
      pendLib (Gg := Gg) (lintest.LinFam.const S) γ S.M.init :=
  pend_allocF R E (lintest.LinFam.const S) hinit

omit hT in
/-- `lin`'s commit, for an update with no result. -/
theorem ansFor_true (i : I) (st : St) : ⊢ ansFor (Gg := Gg) R i st (fun _ => iprop(True)) := by
  iunfold ansFor
  imodintro
  iintro %o %-
  imodintro
  itrivial

omit hT in
/-- `lin`'s commit, for a slot whose answer has the bytes `bs` (`pend_choice`), once the answer `o`
with those bytes is recorded at `γc`: every answer valid at the commit with the bytes `bs` is `o`. -/
theorem ansFor_rec (hinj : ∀ o o', R.encOut o = R.encOut o' → o = o') (γc : GName) (bs : List w8)
    (i : I) (st : St) (o : O) (hb : R.encOut o = bs) :
    dghostVar (GF := GF) γc DFrac.discard (some o) ⊢
      ansFor (Gg := Gg) R i st
        (fun o' => iprop(⌜R.encOut o' = bs⌝ → dghostVar γc DFrac.discard (some o'))) := by
  iintro #Hγ
  iunfold ansFor
  imodintro
  iintro %o' %-
  imodintro
  iintro %hb'
  have ho : o' = o := hinj _ _ (hb'.trans hb.symm)
  rw [ho]
  iexact Hγ

omit hT in
/-- `lin`'s commit, for a slot whose answer has the bytes `bs` (`pend_choice`), when no answer valid
at the commit has them. -/
theorem ansFor_none (γc : GName) (bs : List w8) (i : I) (st : St)
    (hno : ¬ ∃ o, R.encOut o = bs ∧ R.ansOk (R.mi i) st o) :
    ⊢ ansFor (Gg := Gg) R i st
        (fun o' => iprop(⌜R.encOut o' = bs⌝ → dghostVar (GF := GF) γc DFrac.discard (some o'))) := by
  iunfold ansFor
  imodintro
  iintro %o' %ha'
  imodintro
  iintro %hb'
  exfalso
  exact hno ⟨o', hb', ha'⟩

/-- **A read's update with no result**, persistently: it changes nothing. -/
theorem readNoopF (hE : (↑pendN : CoPset) ⊆ ⊤ \ R.Eop) (F : lintest.LinFam GF (linkv.PSet St J))
    (γ : PendNames) (i : I) (hw : R.B.isWrite (R.mi i) = false) :
    pendCtx (Gg := Gg) R F γ ⊢ □ lin (Gg := Gg) R i (fun _ => iprop(True)) := by
  iintro #Hinv
  imodintro
  iapply linF_read_lin R hw
  imodintro
  unfold linF pendCtx
  have hc := pendCtxN_sub _ hE
  iinv Hinv with >Hi Hclose
  iunfold pendBody at Hi
  icases Hi with ⟨%h, %s, %st, %M, %nx, Hv, Hs, Hm, %Hok⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose2
  iexists st
  iframe Hs
  iintro Hs
  imod Hclose2 with -
  rw [R.reads_stay (R.mi i) st hw]
  imod Hclose $$ [Hv Hs Hm] with -
  · inext
    unfold pendBody
    iexists h, s, st, M, nx
    iframe Hv Hs Hm
    ipureintro; exact Hok
  imodintro
  iapply ansFor_true

/-- `readNoopF` at one model `S` (its constant family). -/
theorem readNoop (hE : (↑pendN : CoPset) ⊆ ⊤ \ R.Eop) (S : ModelSpec GF (linkv.PSet St J))
    (γ : PendNames) (i : I) (hw : R.B.isWrite (R.mi i) = false) :
    pendCtx (Gg := Gg) R (lintest.LinFam.const S) γ ⊢ □ lin (Gg := Gg) R i (fun _ => iprop(True)) :=
  readNoopF R hE (lintest.LinFam.const S) γ i hw

/-- **A pending write's update with no result**: it takes effect (once: its token). -/
theorem pend_fire (hE : (↑pendN : CoPset) ⊆ ⊤ \ R.Eop) (F : lintest.LinFam GF (linkv.PSet St J))
    (γ : PendNames) (n : Nat) (i : I) :
    ⊢ pendCtx (Gg := Gg) R F γ -∗ pendTok (Gg := Gg) γ n (R.mi i) -∗
      lin (Gg := Gg) R i (fun _ => iprop(True)) := by
  iintro #Hinv Htok
  unfold lin
  iauintro
  unfold atomic_acc pendCtx
  have hc := pendCtxN_sub _ hE
  iinv Hinv with >Hi Hclose
  iunfold pendBody at Hi
  icases Hi with ⟨%h, %s, %st, %M, %nx, Hv, Hs, Hm, %Hok⟩
  unfold pendTok
  icases ghost_map_lookup $$ Hm Htok with %hn
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose2
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists st
  iframe Hs
  isplit
  · -- abort: nothing moved
    iintro Hs
    imod Hclose2 with -
    imod Hclose $$ [Hv Hs Hm] with -
    · inext
      unfold pendBody
      iexists h, s, st, M, nx
      iframe Hv Hs Hm
      ipureintro; exact Hok
    imodintro
    iexact Htok
  iintro Hs
  imod Hclose2 with -
  imod ghost_map_delete $$ Hm Htok with Hm
  imod Hclose $$ [Hv Hs Hm] with -
  · inext
    unfold pendBody
    iexists h, s, (R.B.step (R.mi i) st).1, GMap.delete n M, nx
    iframe Hv Hs Hm
    ipureintro; exact ⟨Hok.1, pendOk_fire Hok.2 n (R.mi i) hn⟩
  imodintro
  iapply ansFor_true

/-- lintest's update committed at the step of `i` from the invariant's state: the commit branch of
the update `lin` (its abort closes the invariant unchanged), with lintest's continuation at the step's
output. The core of `pend_choice`'s answered cases. -/
theorem pend_commit_core (hE : (↑pendN : CoPset) ⊆ ⊤ \ R.Eop) (F : lintest.LinFam GF (linkv.PSet St J))
    (dec : I → linkv.Ans O → F.D) (hS : PendDec R F dec) (γ : PendNames) (i : I) (K : F.D → IProp GF)
    (E : CoPset) (hsub : ⊤ \ (R.Eop ∪ ↑pendN) ⊆ E) (st : St) (h : List F.D) (s0 : linkv.PSet St J)
    (M : GMap Nat J) (nx : Nat) (Hok : run F.M F.M.init h = some s0 ∧ PendOk R.B s0 st M nx)
    (hg : R.good st) (o : O) (ha : R.ansOk (R.mi i) st o) :
    ⊢ linAU (Gg := Gg) F γ (R.Eop ∪ ↑pendN) K -∗ ghostVar γ.s (1 : Qp).half h -∗
      |={E, ∅}=> ∃ h' s', ghostVar γ.s (1 : Qp).half h' ∗
        ⌜run F.M F.M.init h' = some s' ∧ PendOk R.B s' (R.B.step (R.mi i) st).1 M nx⌝ ∗
        |={∅, E}=> K (dec i (.ok o)) := by
  iintro HU Hv
  imod (fupd_mask_subseteq hsub) with Hclose3
  unfold linAU
  imod HU with ⟨%s, Hl, HU⟩
  unfold pendLib
  icases Hl with ⟨%h0, Hl, %Hr0⟩
  ihave %Heq := ghostVar_agree γ.s h (1 : Qp).half h0 (1 : Qp).half $$ Hv Hl
  subst Heq
  have Hs0 : s = s0 := Option.some.inj (Hr0.symm.trans Hok.1)
  subst Hs0
  obtain ⟨S', Hst, Hok'⟩ := hS.pendOk_ok Hok.2 hg i o ha
  have Hr' := run_snoc F.M F.M.init h s S' _ Hok.1 Hst
  imod ghostVar_update_halves (h ++ [dec i (.ok o)]) γ.s h h $$ Hv Hl
    with ⟨Hv, Hl⟩
  imodintro
  iexists _, S'
  iframe Hv
  isplitr
  · ipureintro; exact ⟨Hr', Hok'⟩
  imod HU $$ %S' %(dec i (.ok o)) [Hl] with HK
  · isplitl [Hl]
    · iexists _
      iframe Hl
      ipureintro; exact Hr'
    · ipureintro; exact Hst
  imod Hclose3 with -
  imodintro
  iexact HK


/-- lintest's update committed with the unknown output `.err` as a pending write, which takes effect
at once (`pendOk_errW`, `pendOk_fire`): the commit of a write's `lin` at a state where no answer with
the prophesied bytes is valid (`pend_choice`; the answer that comes then is impossible). -/
theorem pend_commit_errW (F : lintest.LinFam GF (linkv.PSet St J))
    (dec : I → linkv.Ans O → F.D) (hS : PendDec R F dec) (γ : PendNames) (i : I)
    (hw : R.B.isWrite (R.mi i) = true) (K : F.D → IProp GF)
    (E : CoPset) (hsub : ⊤ \ (R.Eop ∪ ↑pendN) ⊆ E) (st : St) (h : List F.D) (s0 : linkv.PSet St J)
    (M : GMap Nat J) (nx : Nat) (Hok : run F.M F.M.init h = some s0 ∧ PendOk R.B s0 st M nx)
    (hg : R.good st) :
    ⊢ linAU (Gg := Gg) F γ (R.Eop ∪ ↑pendN) K -∗ ghostVar γ.s (1 : Qp).half h -∗
      ghostMapAuth γ.p 1 M -∗
      |={E, ∅}=> ∃ h' s' M' nx', ghostVar γ.s (1 : Qp).half h' ∗ ghostMapAuth γ.p 1 M' ∗
        ⌜run F.M F.M.init h' = some s' ∧ PendOk R.B s' (R.B.step (R.mi i) st).1 M' nx'⌝ ∗
        |={∅, E}=> K (dec i .err) := by
  iintro HU Hv Hm
  imod (fupd_mask_subseteq hsub) with Hclose3
  unfold linAU
  imod HU with ⟨%s, Hl, HU⟩
  unfold pendLib
  icases Hl with ⟨%h0, Hl, %Hr0⟩
  ihave %Heq := ghostVar_agree γ.s h (1 : Qp).half h0 (1 : Qp).half $$ Hv Hl
  subst Heq
  have Hs0 : s = s0 := Option.some.inj (Hr0.symm.trans Hok.1)
  subst Hs0
  obtain ⟨S', Hst, Hok'⟩ := hS.pendOk_errW Hok.2 hg i hw
  have Hr' := run_snoc F.M F.M.init h s S' _ Hok.1 Hst
  imod ghostVar_update_halves (h ++ [dec i .err]) γ.s h h $$ Hv Hl with ⟨Hv, Hl⟩
  imod ghost_map_insert nx (R.mi i) (Hok.2.fresh nx (Nat.le_refl _)) $$ Hm with ⟨Hm, Htok⟩
  icases ghost_map_lookup $$ Hm Htok with %hn
  imod ghost_map_delete $$ Hm Htok with Hm
  imodintro
  iexists _, S', _, nx + 1
  iframe Hv Hm
  isplitr
  · ipureintro; exact ⟨Hr', pendOk_fire Hok' nx (R.mi i) hn⟩
  imod HU $$ %S' %(dec i .err) [Hl] with HK
  · isplitl [Hl]
    · iexists _
      iframe Hl
      ipureintro; exact Hr'
    · ipureintro; exact Hst
  imod Hclose3 with -
  imodintro
  iexact HK

/-- **Node 0's choice** for `Do` (see the file header): from lintest's update for `iv i` (with a
later credit), and the bytes `bs` `Do`'s prophecy says the answer will have, a slot update
committing it at the far side's step if an answer will come (a write's at its one firing; a read's,
which may fire several times, at the first firing at whose state an answer with the bytes `bs` is
valid: the commit invariant at `readN`, with the continuation kept until `Do` returns; the far side's
answer comes after its commit, `ansFor`, so the commit chooses the answer `bs` decodes to, and a
write's firing at a state where it is not valid commits the unknown output, the answer that comes then
being impossible), or a commit now and an update with no result if none will. -/
theorem pend_choice (hE : (↑pendN : CoPset) ⊆ ⊤ \ R.Eop) (F : lintest.LinFam GF (linkv.PSet St J))
    (dec : I → linkv.Ans O → F.D) (hS : PendDec R F dec)
    (hinj : ∀ o o', R.encOut o = R.encOut o' → o = o')
    (γ : PendNames) (i : I) (K : F.D → IProp GF) :
    ⊢ pendCtx (Gg := Gg) R F γ -∗ £ 1 -∗ ▷ linAU (Gg := Gg) F γ (R.Eop ∪ ↑pendN) K -∗
      ∀ (known : Bool) (bs : List w8), |={⊤}=> if known then
        (∃ Φb : O → IProp GF, slotUpd (Gg := Gg) R i Φb ∗
          (∀ o, ⌜R.encOut o = bs⌝ -∗ Φb o -∗ £ 1 ={⊤}=∗ K (dec i (.ok o))))
        else (K (dec i .err) ∗ lin (Gg := Gg) R i (fun _ => iprop(True))) := by
  have hctx := pendCtxN_sub _ hE
  have hsub : ⊤ \ (R.Eop ∪ ↑pendN) ⊆ (⊤ \ R.Eop) \ ↑pendCtxN := by
    intro p hp
    rw [Std.LawfulSet.mem_diff] at hp ⊢
    rw [Std.LawfulSet.mem_union, not_or] at hp
    exact ⟨(Std.LawfulSet.mem_diff).2 ⟨hp.1, hp.2.1⟩,
      fun h => hp.2.2 (nclose_subseteq pendN "ctx" p h)⟩
  have hsub' : ⊤ \ (R.Eop ∪ ↑pendN) ⊆ ⊤ \ ↑pendCtxN := by
    intro p hp
    have := hsub p hp
    rw [Std.LawfulSet.mem_diff] at this ⊢
    exact ⟨CoPset.mem_full, this.2⟩
  have hsubR : ⊤ \ (R.Eop ∪ ↑pendN) ⊆ ((⊤ \ R.Eop) \ ↑pendCtxN) \ ↑readN := by
    intro p hp
    have h1 := hsub p hp
    rw [Std.LawfulSet.mem_diff] at hp ⊢
    rw [Std.LawfulSet.mem_union, not_or] at hp
    exact ⟨h1, fun h => hp.2.2 (nclose_subseteq pendN "read" p h)⟩
  have hreadN : (↑readN : CoPset) ⊆ (⊤ \ R.Eop) \ ↑pendCtxN := readN_sub _ hE
  have hreadT : (↑readN : CoPset) ⊆ ⊤ := fun p _ => CoPset.mem_full
  iintro #Hinv Hlc HU %known %bs
  cases known with
  | true =>
    simp only [↓reduceIte]
    cases hw : R.B.isWrite (R.mi i) with
    | true =>
      -- a write: its one firing (`γf`, exclusive) commits lintest's update, with the answer of the
      -- bytes `bs` if one is valid at the firing's state (recorded at `γc`, the continuation kept
      -- until `Do` returns), and otherwise with the unknown output, as a pending write that takes
      -- effect at once (the answer that comes then is impossible: `ansFor_none`)
      imod dghostVar_alloc (GF := GF) (none : Option O) with ⟨%γc, Hγc⟩
      imod token_alloc (GF := GF) with ⟨%γt, Htok⟩
      imod token_alloc (GF := GF) with ⟨%γf, Hf⟩
      imod inv_alloc readN ⊤ (iprop(
          (linAU (Gg := Gg) F γ (R.Eop ∪ ↑pendN) K ∗ £ 1 ∗
            dghostVar γc (DFrac.own 1) (none : Option O)) ∨
          (token γf ∗ dghostVar γc (DFrac.own 1) (none : Option O)) ∨
          (∃ o : O, ⌜R.encOut o = bs⌝ ∗ dghostVar γc DFrac.discard (some o) ∗ token γf ∗
            (K (dec i (.ok o)) ∨ token γt)))) $$ [HU Hlc Hγc]
        with #Hci
      · iintro !>
        ileft
        iframe HU Hlc Hγc
      imodintro
      iexists (fun o => iprop(⌜R.encOut o = bs⌝ → dghostVar γc DFrac.discard (some o)))
      isplitl [Hf]
      · rw [slotUpd_write R hw]
        unfold lin
        iauintro
        unfold atomic_acc pendCtx
        iinv Hinv with >Hi Hclose
        try (exact hctx)
        iunfold pendBody at Hi
        icases Hi with ⟨%h, %s0, %st, %M, %nx, Hv, Hs, Hm, %Hok⟩
        icases sysState_keep R st $$ Hs with ⟨Hs, %hg⟩
        iinv Hci with Hc Hclosec
        try (exact hreadN)
        iapply fupd_mask_intro Std.LawfulSet.empty_subset
        iintro Hclose2
        isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
        iexists st
        iframe Hs
        isplit
        · -- abort: nothing moved
          iintro Hs
          imod Hclose2 with -
          imod Hclosec $$ [Hc] with -
          · inext; iexact Hc
          imod Hclose $$ [Hv Hs Hm] with -
          · inext
            unfold pendBody
            iexists h, s0, st, M, nx
            iframe Hv Hs Hm
            ipureintro; exact Hok
          imodintro
          iexact Hf
        iintro Hs
        imod Hclose2 with -
        icases Hc with (⟨HU, >Hlc, >Hγc⟩ | ⟨>Hf', -⟩ | Hc)
        · imod (lc_fupd_elim_later (PROP := IProp GF) (E := ((⊤ \ R.Eop) \ ↑pendCtxN) \ ↑readN)
            (P := linAU (Gg := Gg) F γ (R.Eop ∪ ↑pendN) K)) $$ Hlc HU with HU
          by_cases hb : ∃ o, R.encOut o = bs ∧ R.ansOk (R.mi i) st o
          · obtain ⟨o, hb, ha⟩ := hb
            imod pend_commit_core R hE F dec hS γ i K _ hsubR st h s0 M nx Hok hg o ha $$ HU Hv
              with ⟨%h', %s', Hv, %Hok', HK⟩
            imod HK with HK
            imod dghostVar_update (some o) γc none $$ Hγc with Hγc
            imod dghostVar_persist γc 1 (some o) $$ Hγc with #Hγc
            imod Hclosec $$ [HK Hf] with -
            · inext
              iright
              iright
              iexists o
              iframe Hγc Hf
              isplit
              · ipureintro; exact hb
              ileft; iexact HK
            imod Hclose $$ [Hv Hs Hm] with -
            · inext
              unfold pendBody
              iexists h', s', (R.B.step (R.mi i) st).1, M, nx
              iframe Hv Hs Hm
              ipureintro; exact Hok'
            imodintro
            iapply ansFor_rec R hinj γc bs i st o hb $$ Hγc
          · imod pend_commit_errW R F dec hS γ i hw K _ hsubR st h s0 M nx Hok hg $$ HU Hv Hm
              with ⟨%h', %s', %M', %nx', Hv, Hm, %Hok', HK⟩
            imod HK with -
            imod Hclosec $$ [Hf Hγc] with -
            · inext
              iright
              ileft
              iframe Hf Hγc
            imod Hclose $$ [Hv Hs Hm] with -
            · inext
              unfold pendBody
              iexists h', s', (R.B.step (R.mi i) st).1, M', nx'
              iframe Hv Hs Hm
              ipureintro; exact Hok'
            imodintro
            iapply ansFor_none R γc bs i st hb
        · iexfalso
          iapply token_exclusive γf $$ Hf Hf'
        · imod (later_exists_except0 (PROP := IProp GF)) $$ Hc with ⟨%o', Hc⟩
          icases Hc with ⟨-, -, >Hf', -⟩
          iexfalso
          iapply token_exclusive γf $$ Hf Hf'
      · -- `Do`'s return: the answer's bytes are `bs`, so it is the committed output
        iintro %o %hbo HΦ Hlc
        ihave #Hγo := HΦ $$ %hbo
        iinv Hci with Hc Hclosec
        try (exact hreadT)
        icases Hc with (⟨-, -, >Hγc⟩ | ⟨-, >Hγc⟩ | Hc)
        · icases dghostVar_agree γc (none : Option O) (DFrac.own 1) (some o) DFrac.discard
            $$ Hγc Hγo with %h
          cases h
        · icases dghostVar_agree γc (none : Option O) (DFrac.own 1) (some o) DFrac.discard
            $$ Hγc Hγo with %h
          cases h
        · imod (later_exists_except0 (PROP := IProp GF)) $$ Hc with ⟨%o', Hc⟩
          icases Hc with ⟨>%hbo', >#Hγo', >Hf', HK⟩
          icases dghostVar_agree γc (some o') DFrac.discard (some o) DFrac.discard
            $$ Hγo' Hγo with %h
          cases h
          icases HK with (HK | >Htok')
          · imod (lc_fupd_elim_later (PROP := IProp GF) (E := ⊤ \ ↑readN) (P := K (dec i (.ok o)))) $$ Hlc HK
              with HK
            imod Hclosec $$ [Htok Hf'] with -
            · inext
              iright
              iright
              iexists o
              iframe Hγo' Hf'
              isplit
              · ipureintro; exact hbo'
              iright; iexact Htok
            imodintro
            iexact HK
          · iexfalso
            iapply token_exclusive γt $$ Htok Htok'
    | false =>
      -- a read: it commits at the first firing at whose state an answer with the bytes `bs` is valid
      imod dghostVar_alloc (GF := GF) (none : Option O) with ⟨%γc, Hγc⟩
      imod token_alloc (GF := GF) with ⟨%γt, Htok⟩
      imod inv_alloc readN ⊤ (iprop(
          (linAU (Gg := Gg) F γ (R.Eop ∪ ↑pendN) K ∗ £ 1 ∗
            dghostVar γc (DFrac.own 1) (none : Option O)) ∨
          (∃ o : O, ⌜R.encOut o = bs⌝ ∗ dghostVar γc DFrac.discard (some o) ∗
            (K (dec i (.ok o)) ∨ token γt)))) $$ [HU Hlc Hγc]
        with #Hci
      · iintro !>
        ileft
        iframe HU Hlc Hγc
      imodintro
      iexists (fun o => iprop(⌜R.encOut o = bs⌝ → dghostVar γc DFrac.discard (some o)))
      isplitr [Htok]
      · rw [slotUpd_read R hw]
        imodintro
        iapply linF_read_lin R hw
        imodintro
        unfold linF pendCtx
        iinv Hinv with >Hi Hclose
        try (exact hctx)
        iunfold pendBody at Hi
        icases Hi with ⟨%h, %s0, %st, %M, %nx, Hv, Hs, Hm, %Hok⟩
        icases sysState_keep R st $$ Hs with ⟨Hs, %hg⟩
        iinv Hci with Hc Hclosec
        try (exact hreadN)
        have hst := R.reads_stay (R.mi i) st hw
        iapply fupd_mask_intro Std.LawfulSet.empty_subset
        iintro Hclose2
        iexists st
        iframe Hs
        iintro Hs
        imod Hclose2 with -
        by_cases hb : ∃ o, R.encOut o = bs ∧ R.ansOk (R.mi i) st o
        · obtain ⟨o, hb, ha⟩ := hb
          icases Hc with (⟨HU, >Hlc, >Hγc⟩ | Hc)
          · -- the first firing where the answer with the bytes `bs` is valid: commit here
            imod (lc_fupd_elim_later (PROP := IProp GF) (E := ((⊤ \ R.Eop) \ ↑pendCtxN) \ ↑readN)
              (P := linAU (Gg := Gg) F γ (R.Eop ∪ ↑pendN) K)) $$ Hlc HU with HU
            imod pend_commit_core R hE F dec hS γ i K _ hsubR st h s0 M nx Hok hg o ha $$ HU Hv
              with ⟨%h', %s', Hv, %Hok', HK⟩
            imod HK with HK
            imod dghostVar_update (some o) γc none $$ Hγc with Hγc
            imod dghostVar_persist γc 1 (some o) $$ Hγc with #Hγc
            imod Hclosec $$ [HK] with -
            · inext
              iright
              iexists o
              iframe Hγc
              isplit
              · ipureintro; exact hb
              ileft; iexact HK
            imod Hclose $$ [Hv Hs Hm] with -
            · inext
              unfold pendBody
              iexists h', s', (R.B.step (R.mi i) st).1, M, nx
              iframe Hv Hs Hm
              ipureintro; exact Hok'
            imodintro
            iapply ansFor_rec R hinj γc bs i st o hb $$ Hγc
          · -- committed before, with the same bytes: the same output
            imod (later_exists_except0 (PROP := IProp GF)) $$ Hc with ⟨%o', Hc⟩
            icases Hc with ⟨>%hbo', >#Hγo, HK⟩
            imod Hclosec $$ [HK] with -
            · inext
              iright
              iexists o'
              iframe Hγo HK
              ipureintro; exact hbo'
            rw [hst]
            imod Hclose $$ [Hv Hs Hm] with -
            · inext
              unfold pendBody
              iexists h, s0, st, M, nx
              iframe Hv Hs Hm
              ipureintro; exact Hok
            imodintro
            iapply ansFor_rec R hinj γc bs i st o' hbo' $$ Hγo
        · -- another output: nothing to commit
          imod Hclosec $$ [Hc] with -
          · inext; iexact Hc
          rw [hst]
          imod Hclose $$ [Hv Hs Hm] with -
          · inext
            unfold pendBody
            iexists h, s0, st, M, nx
            iframe Hv Hs Hm
            ipureintro; exact Hok
          imodintro
          iapply ansFor_none R γc bs i st hb
      · -- `Do`'s return: the answer's bytes are `bs`, so it is the committed output
        iintro %o %hbo HΦ Hlc
        ihave #Hγo := HΦ $$ %hbo
        iinv Hci with Hc Hclosec
        try (exact hreadT)
        icases Hc with (⟨-, -, >Hγc⟩ | Hc)
        · icases dghostVar_agree γc (none : Option O) (DFrac.own 1) (some o) DFrac.discard
            $$ Hγc Hγo with %h
          cases h
        · imod (later_exists_except0 (PROP := IProp GF)) $$ Hc with ⟨%o', Hc⟩
          icases Hc with ⟨>%hbo', >#Hγo', HK⟩
          icases dghostVar_agree γc (some o') DFrac.discard (some o) DFrac.discard
            $$ Hγo' Hγo with %h
          cases h
          icases HK with (HK | >Htok')
          · imod (lc_fupd_elim_later (PROP := IProp GF) (E := ⊤ \ ↑readN) (P := K (dec i (.ok o)))) $$ Hlc HK
              with HK
            imod Hclosec $$ [Htok] with -
            · inext
              iright
              iexists o
              iframe Hγo'
              isplit
              · ipureintro; exact hbo'
              iright; iexact Htok
            imodintro
            iexact HK
          · iexfalso
            iapply token_exclusive γt $$ Htok Htok'
  | false =>
    -- no answer will come: commit now, with the unknown output
    simp only [Bool.false_eq_true, ↓reduceIte]
    imod (lc_fupd_elim_later (PROP := IProp GF) (E := ⊤)
      (P := linAU (Gg := Gg) F γ (R.Eop ∪ ↑pendN) K)) $$ Hlc HU with HU
    have htop : (↑pendCtxN : CoPset) ⊆ ⊤ := fun p _ => CoPset.mem_full
    unfold pendCtx
    iinv Hinv with >Hi Hclose
    try (exact htop)
    iunfold pendBody at Hi
    icases Hi with ⟨%h, %s0, %st, %M, %nx, Hv, Hs, Hm, %Hok⟩
    icases sysState_keep R st $$ Hs with ⟨Hs, %hg⟩
    imod (fupd_mask_subseteq hsub') with Hclose3
    unfold linAU
    imod HU with ⟨%s, Hl, HU⟩
    unfold pendLib
    icases Hl with ⟨%h0, Hl, %Hr0⟩
    ihave %Heq := ghostVar_agree γ.s h (1 : Qp).half h0 (1 : Qp).half $$ Hv Hl
    subst Heq
    have Hs0 : s = s0 := Option.some.inj (Hr0.symm.trans Hok.1)
    subst Hs0
    cases hw : R.B.isWrite (R.mi i) with
    | true =>
      obtain ⟨S', Hst, Hok'⟩ := hS.pendOk_errW Hok.2 hg i hw
      have Hr' := run_snoc F.M F.M.init h s S' _ Hok.1 Hst
      imod ghostVar_update_halves (h ++ [dec i .err]) γ.s h h $$ Hv Hl with ⟨Hv, Hl⟩
      imod ghost_map_insert nx (R.mi i) (Hok.2.fresh nx (Nat.le_refl _)) $$ Hm with ⟨Hm, Htok⟩
      imod HU $$ %S' %(dec i .err) [Hl] with HK
      · isplitl [Hl]
        · iexists _
          iframe Hl
          ipureintro; exact Hr'
        · ipureintro; exact Hst
      imod Hclose3 with -
      imod Hclose $$ [Hv Hs Hm] with -
      · inext
        unfold pendBody
        iexists _, S', st, GMap.insert nx (R.mi i) M, nx + 1
        iframe Hv Hs Hm
        ipureintro; exact ⟨Hr', Hok'⟩
      imodintro
      iframe HK
      iapply pend_fire R hE F γ nx i $$ [] [Htok]
      · unfold pendCtx; iexact Hinv
      · unfold pendTok; iexact Htok
    | false =>
      obtain ⟨S', Hst, Hok'⟩ := hS.pendOk_errR Hok.2 hg i hw
      have Hr' := run_snoc F.M F.M.init h s S' _ Hok.1 Hst
      imod ghostVar_update_halves (h ++ [dec i .err]) γ.s h h $$ Hv Hl with ⟨Hv, Hl⟩
      imod HU $$ %S' %(dec i .err) [Hl] with HK
      · isplitl [Hl]
        · iexists _
          iframe Hl
          ipureintro; exact Hr'
        · ipureintro; exact Hst
      imod Hclose3 with -
      imod Hclose $$ [Hv Hs Hm] with -
      · inext
        unfold pendBody
        iexists _, S', st, M, nx
        iframe Hv Hs Hm
        ipureintro; exact ⟨Hr', Hok'⟩
      imodintro
      iframe HK
      ihave #Hr := readNoopF R hE F γ i hw $$ [Hinv]
      · unfold pendCtx; iexact Hinv
      iexact Hr


end laws

end github_com.mit_pdos.etcd_grove.examples.lib.remote
end Perennial
