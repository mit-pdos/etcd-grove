/-
Lean-first (no Rocq counterpart).

# etcdapi: the round's facts and the next round (2026-12-06, W2f of `notes/bbolt-etcdapi-proof.md`)

The ghost laws `checkRound` needs after its clients, beside `Round.lean`'s (the seal, the close):
- **the durable log read after the seal** (`read_es0`): the log prefix `es0` durable then holds the
  commit of every known writable committing record of the sealed records `pre`, so each of those is
  settled at `nCommits es0` (`recSettled`);
- **the round's facts** (`roundFacts_of`, `round_facts`): the log `evs` and the clock read once at
  `CheckOperations`, with the closed records, the earlier rounds' closed maps and the round's issued
  map, give `RoundFacts` (its two functions, `callOf` and `decided`, from the agreeing persistent
  facts, `gather` and `Round.fn_of_agree`); `RoundFacts.call_le_ret` is porcupine's `call ≤ return`;
- **porcupine's view of the history** (`opsIoOk_of`): the records' `opRec`s give the operations'
  `ioOk` through the history's decoder, and that the history read through it is `histA abs`;
- **the next round** (`next_closed`): every token of the round and of the earlier ones is settled at
  the audit's index, against the next round's pending transactions.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Round

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI Iris.ProofMode
open github_com.anishathalye.porcupine github_com.anishathalye.porcupine.Theory
open bbolt (Data BktData BoltEnt bktEnts)

section pure
variable [GooseExts]

/-- **Porcupine's `call ≤ return`** of every record, from the round's facts. -/
theorem RoundFacts.call_le_ret {ρ : Nat} {abs : List Rec} {evs es_a : List Ev} {callOf : Tok → Clk}
    {decided : Tok → Option TxnA} (F : RoundFacts ρ abs evs es_a callOf decided) :
    ∀ r ∈ abs, r.call ≤ r.ret := by
  intro r hr
  cases hk : r.out.known
  · have h1 := F.rec_unknown r hr hk
    have h2 := F.rec_bound r hr
    omega
  · rcases F.rec_known r hr hk with ⟨es, τ, hpre, ⟨es0, -, hes⟩, hlt⟩ | ⟨-, -, -, h⟩
    · have hcall : callOf r.tok = (ρ, r.call) := by
        rcases F.rec_call r hr with ⟨-, h⟩ | h
        · rw [hk] at h; cases h
        · exact h
      have hmem : (if r.t.writable && r.t.commit then Ev.commit r.tok r.t τ else Ev.read r.tok τ) ∈ evs :=
        hpre.subset (by rw [hes]; exact List.mem_append_right _ (List.mem_singleton_self _))
      have hc := F.ev_call _ hmem
      have htok : evTok (if r.t.writable && r.t.commit then Ev.commit r.tok r.t τ
          else Ev.read r.tok τ) = r.tok := by split <;> rfl
      have hclk : evClk (if r.t.writable && r.t.commit then Ev.commit r.tok r.t τ
          else Ev.read r.tok τ) = τ := by split <;> rfl
      rw [htok, hclk, hcall] at hc
      unfold clkLe at hc
      unfold clkLt at hlt
      simp only at hc hlt
      omega
    · omega

end pure

section ghost
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]
variable [eg : EtcdapiGS]

/-- A record settled at the index `a`: pending (unknown, a writable transaction that commits), never
asking to commit, or its commit durable at an index at most `a` (persistent). -/
def recSettled (a : Nat) (r : Rec) : IProp GF :=
  iprop(⌜r.out.known = false ∧ r.t.writable = true ∧ r.t.commit = true⌝ ∨ noCommit r.tok ∨
    commitDurLe r.tok a)

instance evOk_persistent e : Persistent (evOk (GF := GF) e) := by
  cases e <;> (unfold evOk; infer_instance)

instance recSettled_persistent a r : Persistent (recSettled (GF := GF) a r) := by
  unfold recSettled; infer_instance

theorem commitDurLe_mono (tok : Tok) {a a' : Nat} (h : a ≤ a') :
    commitDurLe (GF := GF) tok a ⊢ commitDurLe tok a' := by
  unfold commitDurLe
  iintro ⟨%es, %t, %τ, #Hd, %Hm⟩
  iexists es, t, τ
  iframe Hd
  ipureintro; exact ⟨Hm.1, Nat.le_trans Hm.2 h⟩

/-- **Facts gathered into a list of pairs**: the elements `xs`, each giving a persistent `Q (k x) b`
with `R x b` for some `b`, or `P x`. -/
theorem gather {A B : Type} (k : A → Tok) (F : A → IProp GF) (Q : Tok → B → IProp GF)
    [∀ t b, Persistent (Q t b)] (R : A → B → Prop) (P : A → Prop)
    (hF : ∀ x, F x ⊢ (∃ b, Q (k x) b ∗ ⌜R x b⌝) ∨ ⌜P x⌝) : ∀ xs : List A,
    ([∗list] x ∈ xs, F x) ⊢
      ∃ l : List (Tok × B), ([∗list] p ∈ l, Q p.1 p.2) ∗
        ⌜∀ x ∈ xs, (∃ b, (k x, b) ∈ l ∧ R x b) ∨ P x⌝
  | [] => by
    iintro -
    iexists []
    isplitl
    · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2; iempintro
    · ipureintro; intro x hx; cases hx
  | x :: xs => by
    iintro H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨Hx, Hxs⟩
    icases gather k F Q R P hF xs $$ Hxs with ⟨%l, Hl, %Hl⟩
    icases hF x $$ Hx with (⟨%b, Hq, %Hr⟩ | %Hp)
    · iexists (k x, b) :: l
      isplitl
      · iapply BigSepL.bigSepL_cons.2; iframe
      · ipureintro
        intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · left; exact ⟨b, List.mem_cons_self .., Hr⟩
        · rcases Hl y hy with ⟨b', hb', hr'⟩ | hp
          · left; exact ⟨b', List.mem_cons_of_mem _ hb', hr'⟩
          · right; exact hp
    · iexists l
      iframe Hl
      ipureintro
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · right; exact Hp
      · exact Hl y hy

theorem tokCall_agree (tok : Tok) (τ1 τ2 : Clk) :
    (tokCall (GF := GF) tok τ1 ∗ tokCall tok τ2 : IProp GF) ⊢ ⌜τ1 = τ2⌝ := by
  unfold tokCall
  iintro ⟨⟨H1, -, -⟩, ⟨H2, -, -⟩⟩
  iapply mono_list_idx_agree tok.c 0 τ1 τ2 $$ H1 H2

theorem dec_agree (tok : Tok) (o1 o2 : Option TxnA) :
    (monoListIdxOwn (GF := GF) tok.a 0 o1 ∗ monoListIdxOwn tok.a 0 o2 : IProp GF) ⊢ ⌜o1 = o2⌝ := by
  iintro ⟨H1, H2⟩
  iapply mono_list_idx_agree tok.a 0 o1 o2 $$ H1 H2

/-- The records' tokens are distinct (their `recTok`s are exclusive). -/
theorem recToks_nodup : ∀ abs : List Rec,
    ([∗list] r ∈ abs, recTok (GF := GF) r.tok) ⊢ ⌜(abs.map Rec.tok).Nodup⌝
  | [] => by iintro -; ipureintro; exact List.nodup_nil
  | r :: abs => by
    iintro H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨Hr, Hs⟩
    by_cases hm : r.tok ∈ abs.map Rec.tok
    · obtain ⟨r', hr', he⟩ := List.mem_map.1 hm
      icases BigSepL.bigSepL_mem (Φ := fun r : Rec => recTok (GF := GF) r.tok) hr' $$ Hs with Hr'
      rw [he]
      unfold recTok
      iexfalso
      iapply token_exclusive $$ Hr Hr'
    · ihave %Hn := recToks_nodup abs $$ Hs
      ipureintro
      exact List.nodup_cons.2 ⟨hm, Hn⟩

/-- The records' facts, out of their `opRec`s. -/
theorem opRecs_recOk (ρ : Nat) : ∀ (ops : List Operation) (abs : List Rec),
    ([∗list] o;r ∈ ops;abs, opRec (GF := GF) ρ o r) ⊢ [∗list] r ∈ abs, recOk ρ r
  | [], abs => by
    iintro H
    ihave %h := BigSepL2.bigSepL2_length $$ H
    have : abs = [] := List.eq_nil_of_length_eq_zero (by simpa using h.symm)
    subst this
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2; iempintro
  | o :: ops, abs => by
    iintro H
    icases BigSepL2.bigSepL2_cons_inv_left.1 $$ H with ⟨%r, %rs, %hr, Ho, Hs⟩
    subst hr
    iapply BigSepL.bigSepL_cons.2
    isplitl [Ho]
    · unfold opRec; icases Ho with ⟨-, -, Hr⟩; iexact Hr
    · iapply opRecs_recOk ρ ops rs $$ Hs

/-- The records' `ioRep`s, out of their `opRec`s. -/
theorem opRecs_ioRep (ρ : Nat) : ∀ (ops : List Operation) (abs : List Rec),
    ([∗list] o;r ∈ ops;abs, opRec (GF := GF) ρ o r) ⊢
      [∗list] o;a ∈ ops;abs.map (fun r => (r.t, r.out)), ioRep o.Input' o.Output' a
  | [], abs => by
    iintro H
    ihave %h := BigSepL2.bigSepL2_length $$ H
    have : abs = [] := List.eq_nil_of_length_eq_zero (by simpa using h.symm)
    subst this
    simp only [List.map_nil]
    iapply (BigSepL2.bigSepL2_nil (PROP := IProp GF)).2; iempintro
  | o :: ops, abs => by
    iintro H
    icases BigSepL2.bigSepL2_cons_inv_left.1 $$ H with ⟨%r, %rs, %hr, Ho, Hs⟩
    subst hr
    simp only [List.map_cons]
    iapply BigSepL2.bigSepL2_cons.2
    isplitl [Ho]
    · unfold opRec; icases Ho with ⟨Hi, -, -⟩; iexact Hi
    · iapply opRecs_ioRep ρ ops rs $$ Hs

/-- The records' times, out of their `opRec`s. -/
theorem opRecs_times (ρ : Nat) (ops : List Operation) (abs : List Rec) :
    ([∗list] o;r ∈ ops;abs, opRec (GF := GF) ρ o r) ⊢
      ⌜ops.length = abs.length ∧ ∀ (k : Nat) (o : Operation) (r : Rec), ops[k]? = some o →
        abs[k]? = some r → sint.Z o.Call' = (r.call : Int) ∧ sint.Z o.Return' = (r.ret : Int)⌝ := by
  iintro #H
  ihave %hl := BigSepL2.bigSepL2_length $$ H
  iapply (pure_and (PROP := IProp GF)).1
  isplit
  · ipureintro; exact hl
  iapply (pure_forall (PROP := IProp GF)).2
  iintro %k
  iapply (pure_forall (PROP := IProp GF)).2
  iintro %o
  iapply (pure_forall (PROP := IProp GF)).2
  iintro %r
  by_cases ho : ops[k]? = some o
  · by_cases hr : abs[k]? = some r
    · ihave Hk := BigSepL2.bigSepL2_lookup (Φ := fun _ o r => opRec (GF := GF) ρ o r) ho hr $$ H
      unfold opRec
      icases Hk with ⟨-, %Ht, -⟩
      ipureintro; intro _ _; exact Ht
    · ipureintro; intro _ h; exact absurd h hr
  · ipureintro; intro h; exact absurd h ho

/-- **Porcupine's view of the closed history**: through the history's decoder, every operation's
`ioOk`, and the history read through it is the records' abstract history. -/
theorem opsIoOk_of (ρ : Nat) (ops : List Operation) (abs : List Rec) (D : Data) :
    ([∗list] o;r ∈ ops;abs, opRec (GF := GF) ρ o r) ⊢
      opsIoOk (etcdapiS (GF := GF) (decOfHist ops (abs.map fun r => (r.t, r.out))) D) ops ∗
      ⌜DecAgrees (decOfHist ops (abs.map fun r => (r.t, r.out))) (histOf ops) (histA abs)⌝ := by
  iintro #H
  ihave #Hio := opRecs_ioRep ρ ops abs $$ H
  ihave %Hdec := decOfHist_ok ops (abs.map fun r => (r.t, r.out)) $$ Hio
  ihave %Ht := opRecs_times ρ ops abs $$ H
  ihave %hl := BigSepL2.bigSepL2_length $$ Hio
  isplitl
  · unfold opsIoOk
    iapply BigSepL.bigSepL_forall_elim
    iintro %k %o %ho
    have hk : k < (abs.map fun r => (r.t, r.out)).length := by
      rw [← hl]; exact (List.getElem?_eq_some_iff.1 ho).1
    obtain ⟨a, ha⟩ : ∃ a, (abs.map fun r => (r.t, r.out))[k]? = some a :=
      ⟨_, List.getElem?_eq_getElem hk⟩
    ihave Hk := BigSepL2.bigSepL2_lookup (Φ := fun _ o a => ioRep (GF := GF) o.Input' o.Output' a)
      ho ha $$ Hio
    simp only [etcdapiS]
    iexists a
    iframe Hk
    ipureintro
    exact Hdec k o a ho ha
  · ipureintro
    refine ⟨by simp [histOf, histA, Ht.1], fun k o a ho ha => ?_⟩
    simp only [histOf, List.getElem?_map] at ho
    simp only [histA, List.getElem?_map] at ha
    cases hok : ops[k]? with
    | none => rw [hok] at ho; cases ho
    | some o' =>
    cases hak : abs[k]? with
    | none => rw [hak] at ha; cases ha
    | some r =>
    rw [hok] at ho; rw [hak] at ha
    simp only [Option.map_some, Option.some.injEq] at ho ha
    subst ho ha
    have hd := Hdec k o' (r.t, r.out) hok (by simp [List.getElem?_map, hak])
    have htm := Ht.2 k o' r hok hak
    exact ⟨hd, htm.1, htm.2⟩

/-- The logical namespaces of the log and the clock are disjoint. -/
theorem clkN_sub_log : (↑clkN : CoPset) ⊆ ⊤ \ ↑logN := by
  intro x hx
  rw [Iris.Std.LawfulSet.mem_diff]
  refine ⟨CoPset.mem_full, fun h' => ?_⟩
  unfold clkN at hx; unfold logN at h'
  exact ndot_ne_disjoint etcdapiN (show "clk" ≠ "log" by decide) x ⟨hx, h'⟩

/-- A state value made read-only. -/
theorem stateOwn_persist (l : Loc) (D : Data) :
    stateOwn (GF := GF) (DFrac.own 1) l D ⊢ |==> stateRep l D := by
  unfold stateRep stateOwn
  iintro ⟨%M, Hm, %HM, #Hb⟩
  imod (ownMap_persist _ _ _) $$ Hm with #Hm
  imodintro
  iexists M
  iframe Hm Hb
  ipureintro; exact HM

/-- **The durable log read after the seal** (see the file header): `es0`, durable, after the last
audit's prefix, and every sealed record settled at its index. -/
theorem read_es0 (E : CoPset) (hE : ↑logN ⊆ E) (ρ : Nat) (es_a : List Ev) (pre : List Rec) :
    £ 1 ∗ logCtx (GF := GF) ∗ evDur es_a ∗ ([∗list] r ∈ pre, recOk ρ r) ⊢ |={E}=>
      ∃ es0, evDur es0 ∗ ⌜es_a <+: es0⌝ ∗ [∗list] r ∈ pre, recSettled (nCommits es0) r := by
  iintro ⟨Hlc, #Hlog, #Ha, #Hrecs⟩
  unfold logCtx
  imod inv_acc (E := E) hE $$ Hlog with ⟨Hi, Hclose⟩
  imod lc_fupd_elim_later $$ Hlc Hi with Hi
  unfold logInv
  icases Hi with ⟨%g, %gs, %γE, %evs, %δ, Hgs, %Hg, HE, Hd, Hgen, %Hwf, #Hok, Hsp⟩
  ihave #H0 := monoListLbOwn_get eg.dur 1 (durPre evs δ) $$ Hd
  unfold evDur
  ihave %Hpa := mono_list_auth_lb_valid eg.dur 1 (durPre evs δ) es_a $$ Hd Ha
  ihave %Hc : ⌜∀ r ∈ pre, r.out.known = true → r.t.writable = true → r.t.commit = true →
      ∃ τ, Ev.commit r.tok r.t τ ∈ durPre evs δ⌝ $$ [Hd]
  · iapply (pure_forall (PROP := IProp GF)).2
    iintro %r
    by_cases hr : r ∈ pre
    · by_cases hk : r.out.known = true
      · ihave Hr := BigSepL.bigSepL_mem (Φ := fun r : Rec => recOk (GF := GF) ρ r) hr $$ Hrecs
        unfold recOk recOut knownEvB
        rw [if_pos hk]
        icases Hr with ⟨-, -, (⟨%es, %τ, #Hes, %Hk⟩ | %Hdf)⟩
        · unfold evDur
          ihave %Hp := mono_list_auth_lb_valid eg.dur 1 (durPre evs δ) es $$ Hd Hes
          ipureintro
          intro _ _ hw hc
          obtain ⟨es1, -, hes⟩ := Hk.1
          refine ⟨τ, Hp.2.subset ?_⟩
          rw [hes, hw, hc]
          exact List.mem_append_right _ (List.mem_singleton_self _)
        · ipureintro; intro _ _ hw; rw [Hdf.1] at hw; cases hw
      · ipureintro; intro _ h; exact absurd h hk
    · ipureintro; intro h; exact absurd h hr
  imod Hclose $$ [Hgs HE Hd Hgen Hsp] with -
  · inext
    iexists g, gs, γE, evs, δ
    iframe
    isplitr
    · ipureintro; exact Hg
    isplitr
    · ipureintro; exact Hwf
    iexact Hok
  imodintro
  iexists durPre evs δ
  iframe H0
  isplitr
  · ipureintro; exact Hpa.2
  iapply BigSepL.bigSepL_forall_elim
  iintro %k %r %hkr
  have hr : r ∈ pre := List.mem_of_getElem? hkr
  ihave Hr := BigSepL.bigSepL_mem (Φ := fun r : Rec => recOk (GF := GF) ρ r) hr $$ Hrecs
  unfold recOk recSettled
  icases Hr with ⟨-, (⟨%Hwc, -⟩ | #Hn), -⟩
  · cases hk : r.out.known
    · ileft; ipureintro; exact ⟨rfl, Hwc⟩
    · obtain ⟨τ, hτ⟩ := Hc r hr hk Hwc.1 Hwc.2
      iright; iright
      unfold commitDurLe
      iexists durPre evs δ, r.t, τ
      unfold evDur
      iframe H0
      ipureintro; exact ⟨hτ, Nat.le_refl _⟩
  · iright; ileft; iexact Hn

end ghost

end bbolt_etcdapi
end EtcdGrove
end Perennial
