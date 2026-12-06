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

/-- The records the next round keeps pending (unknown, writable, committing), as pairs. -/
def keepPs (l : List Rec) : List (Tok × TxnA) :=
  (l.filter fun r => !r.out.known && r.t.writable && r.t.commit).map fun r => (r.tok, r.t)

theorem keepPs_snoc (l : List Rec) (r : Rec) :
    keepPs (l ++ [r]) =
      keepPs l ++ (if (!r.out.known && r.t.writable && r.t.commit) = true then [(r.tok, r.t)] else []) := by
  unfold keepPs
  rw [List.filter_append, List.map_append]
  by_cases h : (!r.out.known && r.t.writable && r.t.commit) = true
  · simp [h]
  · simp [h]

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

-- (named apart from `SrvLaws.lean`'s `evOk_persistent`: the Link imports both)
instance evOk_persistent_round e : Persistent (evOk (GF := GF) e) := by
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

/-- A token's commit decision `o` (`askedCommit`'s `some t`, `noCommit`'s `none`). -/
def decQ (tok : Tok) (o : Option TxnA) : IProp GF := monoListIdxOwn tok.a 0 o

instance decQ_persistent tok o : Persistent (decQ (GF := GF) tok o) := by
  unfold decQ; infer_instance

theorem decQ_agree (tok : Tok) (o1 o2 : Option TxnA) :
    (decQ (GF := GF) tok o1 ∗ decQ tok o2 : IProp GF) ⊢ ⌜o1 = o2⌝ := by
  unfold decQ; exact dec_agree tok o1 o2

theorem evOk_call (e : Ev) :
    evOk (GF := GF) e ⊢ (∃ c, tokCall (evTok e) c ∗ ⌜clkLe c (evClk e)⌝) ∨ ⌜False⌝ := by
  unfold evOk
  iintro ⟨-, ⟨%c, #Hc, %h⟩, -⟩
  ileft; iexists c; iframe Hc; ipureintro; exact h

theorem recOk_call (ρ : Nat) (r : Rec) :
    recOk (GF := GF) ρ r ⊢ (∃ c, tokCall r.tok c ∗ ⌜c = (ρ, r.call)⌝) ∨ ⌜r.call = 0 ∧ r.out.known = false⌝ := by
  unfold recOk
  iintro ⟨(#Hc | %h), -, -⟩
  · ileft; iexists (ρ, r.call); iframe Hc; ipureintro; rfl
  · iright; ipureintro; exact h

theorem evOk_dec (e : Ev) :
    evOk (GF := GF) e ⊢ (∃ o, decQ (evTok e) o ∗ ⌜∀ tok t τ, e = Ev.commit tok t τ → o = some t⌝) ∨
      ⌜∀ tok t τ, e ≠ Ev.commit tok t τ⌝ := by
  cases e with
  | commit tok t τ =>
    unfold evOk askedCommit
    iintro ⟨-, -, ⟨#Ha, -⟩⟩
    ileft; iexists some t
    unfold decQ
    simp only [evTok]
    isplitr
    · iexact Ha
    ipureintro
    intro tok' t' τ' he
    cases he; rfl
  | read tok τ =>
    iintro -
    iright; ipureintro
    intro tok' t' τ' he; cases he

theorem recOk_dec (ρ : Nat) (r : Rec) :
    recOk (GF := GF) ρ r ⊢ (∃ o, decQ r.tok o ∗
      ⌜(o = some r.t ∧ r.t.writable = true ∧ r.t.commit = true) ∨ o = none⌝) ∨ ⌜False⌝ := by
  unfold recOk
  iintro ⟨-, (⟨%Hwc, #Ha⟩ | #Hn), -⟩
  · unfold askedCommit
    icases Ha with ⟨#Ha, -⟩
    ileft; iexists some r.t
    unfold decQ
    iframe Ha
    ipureintro; left; exact ⟨rfl, Hwc⟩
  · unfold noCommit
    ileft; iexists none
    unfold decQ
    iframe Hn
    ipureintro; right; rfl

/-- **The round's facts** from the opened log (its durable prefix's authority, its events' facts) and
clock (its readings' authority, last `(ρ + 1, c)`), the rounds' names, the earlier rounds' closed maps,
the round's issued map, and the closed records' facts (see the file header); the audit's prefix `es`,
durable, is a prefix of the log. -/
theorem roundFacts_of (ρ c : Nat) (evs : List Ev) (δ : Nat) (L : List Clk) (rounds : List RoundNames)
    (γr : RoundNames) (ps : List (Tok × TxnA)) (es_a es : List Ev) (abs : List Rec) (I : GMap Tok Unit)
    (hwf : LogWf evs δ) (hL : L.getLast? = some ((ρ + 1, c) : Clk) ∧ L.Pairwise clkLt)
    (hlen : rounds.length = ρ + 1) (hold : ∀ e ∈ es_a, (evClk e).1 ≤ ρ)
    (hI : ∀ tok, (I !! tok).isSome → tok ∈ abs.map Rec.tok) (hcb : ∀ r ∈ abs, r.call < neverN)
    (hnd : (abs.map Rec.tok).Nodup) :
    ⊢ monoListAuthOwn (GF := GF) eg.dur 1 (durPre evs δ) -∗ monoListAuthOwn eg.clk 1 L -∗
      monoListAuthOwn eg.rounds 1 (rounds ++ [γr]) -∗
      ([∗list] γ ∈ rounds, roundClosed ps (nCommits es_a) γ) -∗ ghostMapAuth γr.iss 1 I -∗
      ([∗list] p ∈ ps, ghostMapElem γr.iss p.1 DFrac.discard ()) -∗ ([∗list] e ∈ evs, evOk e) -∗
      ([∗list] r ∈ abs, recOk (ρ + 1) r) -∗ evDur es_a -∗ evDur es -∗
      ⌜∃ callOf decided, RoundFacts (ρ + 1) abs evs es_a callOf decided ∧ es <+: evs⌝ := by
  iintro Hd Hc Hr Hcl HI #Hps #Hevs #Hrecs #Ha #He
  unfold evDur
  ihave %Hpa := mono_list_auth_lb_valid eg.dur 1 (durPre evs δ) es_a $$ Hd Ha
  ihave %Hpe := mono_list_auth_lb_valid eg.dur 1 (durPre evs δ) es $$ Hd He
  have hdp := durPre_prefix evs δ
  ihave %Hnow : ⌜∀ e ∈ evs, (evClk e).1 ≤ ρ + 1⌝ $$ [Hc]
  · iapply (pure_forall (PROP := IProp GF)).2
    iintro %e
    by_cases he : e ∈ evs
    · ihave He' := BigSepL.bigSepL_mem (Φ := fun e : Ev => evOk (GF := GF) e) he $$ Hevs
      unfold evOk clkLb
      icases He' with ⟨⟨%L0, Hlb, %hτ⟩, -, -⟩
      ihave %Hp := mono_list_auth_lb_valid eg.clk 1 L L0 $$ Hc Hlb
      ipureintro
      intro _
      rcases clk_le_last hL.1 hL.2 (Hp.2.subset hτ) with h | h
      · simp [h]
      · unfold clkLt at h; simp only at h; omega
    · ipureintro; intro h; exact absurd h he
  ihave %Hwin : ⌜∀ tok t τ, Ev.commit tok t τ ∈ evs.drop es_a.length → tok ∈ abs.map Rec.tok⌝
    $$ [Hr Hcl HI Hd]
  · iapply (pure_forall (PROP := IProp GF)).2; iintro %tok
    iapply (pure_forall (PROP := IProp GF)).2; iintro %t
    iapply (pure_forall (PROP := IProp GF)).2; iintro %τ
    by_cases hd : Ev.commit tok t τ ∈ evs.drop es_a.length
    · have he : Ev.commit tok t τ ∈ evs := List.mem_of_mem_drop hd
      ihave He' := BigSepL.bigSepL_mem (Φ := fun e : Ev => evOk (GF := GF) e) he $$ Hevs
      unfold evOk
      try simp only [evTok, evClk]
      icases He' with ⟨-, ⟨%c', #Hcall, %hle⟩, #Hask⟩
      unfold tokCall issuedIn roundIs
      icases Hcall with ⟨-, -, ⟨%γ, #Hri, #Hel⟩⟩
      ihave %Hγ := mono_list_auth_idx_lookup eg.rounds 1 (rounds ++ [γr]) c'.1 γ $$ Hr Hri
      by_cases hc1 : c'.1 < rounds.length
      · rw [List.getElem?_append_left hc1] at Hγ
        ihave Hcli := BigSepL.bigSepL_lookup (Φ := fun _ γ => roundClosed (GF := GF) ps (nCommits es_a) γ)
          Hγ $$ Hcl
        unfold roundClosed
        icases Hcli with ⟨%I', HI', #Hset⟩
        ihave %HIt := ghost_map_lookup $$ HI' Hel
        ihave Hs := BigSepM.bigSepM_lookup (Φ := fun tok _ => tokSettled (GF := GF) ps (nCommits es_a) tok)
          HIt $$ Hset
        unfold tokSettled
        icases Hs with (%Hp | #Hn | #Hdur)
        · obtain ⟨p, hp, hpt⟩ := List.mem_map.1 Hp
          ihave Hpe := BigSepL.bigSepL_mem
            (Φ := fun p : Tok × TxnA => ghostMapElem (GF := GF) γr.iss p.1 DFrac.discard ()) hp $$ Hps
          rw [hpt]
          ihave %HIp := ghost_map_lookup $$ HI Hpe
          ipureintro; intro _; exact hI tok (Option.isSome_iff_exists.2 ⟨(), HIp⟩)
        · unfold askedCommit noCommit
          icases Hask with ⟨#Hask1, -⟩
          ihave %Hag := mono_list_idx_agree tok.a 0 _ _ $$ Hask1 Hn
          cases Hag
        · unfold commitDurLe
          icases Hdur with ⟨%es'', %t', %τ', #Hes'', %Hm⟩
          unfold evDur
          ihave %Hp'' := mono_list_auth_lb_valid eg.dur 1 (durPre evs δ) es'' $$ Hd Hes''
          ipureintro; intro hd'
          exact (commit_not_after hwf (Hpa.2.trans hdp) (Hp''.2.trans hdp) Hm.2 Hm.1 hd').elim
      · have hlt := (List.getElem?_eq_some_iff.1 Hγ).1
        simp only [List.length_append, List.length_singleton] at hlt
        have hc2 : c'.1 = rounds.length := by omega
        rw [List.getElem?_append_right (by omega), hc2, Nat.sub_self] at Hγ
        simp only [List.getElem?_cons_zero, Option.some.injEq] at Hγ
        subst Hγ
        ihave %HIt := ghost_map_lookup $$ HI Hel
        ipureintro; intro _; exact hI tok (Option.isSome_iff_exists.2 ⟨(), HIt⟩)
    · ipureintro; intro h; exact absurd h hd
  ihave %Hkn : ⌜∀ r ∈ abs, r.out.known = true →
      (∃ es τ, es <+: evs ∧ knownEvP r.tok r.t r.out.results es τ ∧ clkLt τ (ρ + 1, r.ret)) ∨
        (r.t.writable = false ∧ r.t.ops = [] ∧ r.out.results = [] ∧ r.call < r.ret)⌝ $$ [Hd]
  · iapply (pure_forall (PROP := IProp GF)).2
    iintro %r
    by_cases hr : r ∈ abs
    · by_cases hk : r.out.known = true
      · ihave Hr := BigSepL.bigSepL_mem (Φ := fun r : Rec => recOk (GF := GF) (ρ + 1) r) hr $$ Hrecs
        unfold recOk recOut knownEvB
        rw [if_pos hk]
        icases Hr with ⟨-, -, (⟨%es', %τ, #Hes, %Hk⟩ | %Hdf)⟩
        · unfold evDur
          ihave %Hp := mono_list_auth_lb_valid eg.dur 1 (durPre evs δ) es' $$ Hd Hes
          ipureintro
          intro _ _
          left; exact ⟨es', τ, Hp.2.trans hdp, Hk.1, Hk.2⟩
        · ipureintro; intro _ _; right; exact Hdf
      · ipureintro; intro _ h; exact absurd h hk
    · ipureintro; intro h; exact absurd h hr
  ihave %Hun : ⌜∀ r ∈ abs, r.out.known = false → r.ret = neverN⌝ $$ []
  · iapply (pure_forall (PROP := IProp GF)).2
    iintro %r
    by_cases hr : r ∈ abs
    · by_cases hk : r.out.known = false
      · ihave Hr := BigSepL.bigSepL_mem (Φ := fun r : Rec => recOk (GF := GF) (ρ + 1) r) hr $$ Hrecs
        unfold recOk recOut
        rw [if_neg (by rw [hk]; decide)]
        icases Hr with ⟨-, -, %Hret⟩
        ipureintro; intro _ _; exact Hret
      · ipureintro; intro _ h; exact absurd h hk
    · ipureintro; intro h; exact absurd h hr
  icases gather evTok evOk tokCall (fun e c => clkLe c (evClk e)) (fun _ => False) evOk_call evs $$ Hevs
    with ⟨%lce, #Hlce, %Hlce⟩
  icases gather Rec.tok (recOk (ρ + 1)) tokCall (fun r c => c = ((ρ + 1, r.call) : Clk))
    (fun r => r.call = 0 ∧ r.out.known = false) (recOk_call (ρ + 1)) abs $$ Hrecs with ⟨%lcr, #Hlcr, %Hlcr⟩
  icases gather evTok evOk decQ (fun e o => ∀ tok t τ, e = Ev.commit tok t τ → o = some t)
    (fun e => ∀ tok t τ, e ≠ Ev.commit tok t τ) evOk_dec evs $$ Hevs with ⟨%lde, #Hlde, %Hlde⟩
  icases gather Rec.tok (recOk (ρ + 1)) decQ
    (fun r o => (o = some r.t ∧ r.t.writable = true ∧ r.t.commit = true) ∨ o = none) (fun _ => False)
    (recOk_dec (ρ + 1)) abs $$ Hrecs with ⟨%ldr, #Hldr, %Hldr⟩
  ihave %Fc := fn_of_agree tokCall tokCall_agree (lce ++ lcr) $$ [Hlce Hlcr]
  · iapply BigSepL.bigSepL_append.2
    isplitl [Hlce]
    · iexact Hlce
    · iexact Hlcr
  ihave %Fd := fn_of_agree decQ decQ_agree (lde ++ ldr) $$ [Hlde Hldr]
  · iapply BigSepL.bigSepL_append.2
    isplitl [Hlde]
    · iexact Hlde
    · iexact Hldr
  ipureintro
  have Fc' : ∀ tok τ, (tok, τ) ∈ lce ++ lcr → ((lce ++ lcr).lookup tok).getD default = τ :=
    fun tok τ h => Fc (tok, τ) h
  have Fd' : ∀ tok o, (tok, o) ∈ lde ++ ldr → ((lde ++ ldr).lookup tok).getD default = o :=
    fun tok o h => Fd (tok, o) h
  refine ⟨fun tok => ((lce ++ lcr).lookup tok).getD default,
    fun tok => ((lde ++ ldr).lookup tok).getD default,
    ⟨hnd, ⟨δ, hwf⟩, Hpa.2.trans hdp, fun e he => Nat.lt_succ_of_le (hold e he), Hnow, ?_, ?_, Hwin, ?_,
      ?_, Hkn, Hun, hcb⟩, Hpe.2.trans hdp⟩
  · intro e he
    rcases Hlce e he with ⟨c, hc, hr⟩ | hf
    · show clkLe (((lce ++ lcr).lookup (evTok e)).getD default) (evClk e)
      rw [Fc' _ _ (List.mem_append_left _ hc)]; exact hr
    · exact hf.elim
  · intro tok t τ he
    rcases Hlde _ he with ⟨o, ho, hr⟩ | hn
    · show ((lde ++ ldr).lookup tok).getD default = some t
      have := Fd' _ _ (List.mem_append_left _ ho)
      simp only [evTok] at this
      rw [this]; exact hr tok t τ rfl
    · exact (hn tok t τ rfl).elim
  · intro r hr
    rcases Hlcr r hr with ⟨c, hc, rfl⟩ | h
    · right
      show ((lce ++ lcr).lookup r.tok).getD default = _
      exact Fc' _ _ (List.mem_append_right _ hc)
    · left; exact h
  · intro r hr
    rcases Hldr r hr with ⟨o, ho, (⟨rfl, hw, hc⟩ | rfl)⟩ | hf
    · left
      refine ⟨hw, hc, ?_⟩
      show ((lde ++ ldr).lookup r.tok).getD default = _
      exact Fd' _ _ (List.mem_append_right _ ho)
    · right
      show ((lde ++ ldr).lookup r.tok).getD default = _
      exact Fd' _ _ (List.mem_append_right _ ho)
    · exact hf.elim

/-- **The round's facts** (`roundFacts_of`), the log and the clock opened at `CheckOperations`. -/
theorem round_facts (ρ c : Nat) (rounds : List RoundNames) (γr : RoundNames) (ps : List (Tok × TxnA))
    (es_a es : List Ev) (abs : List Rec) (I : GMap Tok Unit)
    (hlen : rounds.length = ρ + 1) (hold : ∀ e ∈ es_a, (evClk e).1 ≤ ρ)
    (hI : ∀ tok, (I !! tok).isSome → tok ∈ abs.map Rec.tok) (hcb : ∀ r ∈ abs, r.call < neverN)
    (hnd : (abs.map Rec.tok).Nodup) :
    £ 1 ∗ £ 1 ∗ logCtx (GF := GF) ∗ clkCtx ∗ ghostVar eg.cur (1 : Qp).half ((ρ + 1, c) : Clk) ∗
      monoListAuthOwn eg.rounds 1 (rounds ++ [γr]) ∗
      ([∗list] γ ∈ rounds, roundClosed ps (nCommits es_a) γ) ∗ ghostMapAuth γr.iss 1 I ∗
      ([∗list] p ∈ ps, ghostMapElem γr.iss p.1 DFrac.discard ()) ∗
      ([∗list] r ∈ abs, recOk (ρ + 1) r) ∗ evDur es_a ∗ evDur es ⊢ |={⊤}=>
    ghostVar eg.cur (1 : Qp).half ((ρ + 1, c) : Clk) ∗ monoListAuthOwn eg.rounds 1 (rounds ++ [γr]) ∗
      ([∗list] γ ∈ rounds, roundClosed ps (nCommits es_a) γ) ∗ ghostMapAuth γr.iss 1 I ∗
      ⌜∃ evs callOf decided, RoundFacts (ρ + 1) abs evs es_a callOf decided ∧ es <+: evs⌝ := by
  iintro ⟨Hlc1, Hlc2, #Hlog, #Hclk, Hcur, Hr, Hcl, HI, #Hps, #Hrecs, #Ha, #He⟩
  unfold logCtx clkCtx
  imod inv_acc (E := ⊤) (fun _ _ => CoPset.mem_full) $$ Hlog with ⟨Hi, Hclose⟩
  imod lc_fupd_elim_later $$ Hlc1 Hi with Hi
  unfold logInv
  icases Hi with ⟨%g, %gs, %γE, %evs, %δ, Hgs, %Hg, HE, Hd, Hgen, %Hwf, #Hok, Hsp⟩
  imod inv_acc (E := ⊤ \ ↑logN) clkN_sub_log $$ Hclk with ⟨Hci, Hclose2⟩
  imod lc_fupd_elim_later $$ Hlc2 Hci with Hci
  unfold clkInv
  icases Hci with ⟨%L, %cur, Hca, Hc, %hL⟩
  ihave %Hcur := ghostVar_agree eg.cur cur (1 : Qp).half ((ρ + 1, c) : Clk) (1 : Qp).half $$ Hc Hcur
  subst Hcur
  ihave %HF := roundFacts_of ρ c evs δ L rounds γr ps es_a es abs I Hwf hL hlen hold hI hcb hnd
    $$ Hd Hca Hr Hcl HI Hps Hok Hrecs Ha He
  imod Hclose2 $$ [Hca Hc] with -
  · inext; iexists L, ((ρ + 1, c) : Clk); iframe; ipureintro; exact hL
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
  iframe
  ipureintro
  obtain ⟨callOf, decided, F, hes⟩ := HF
  exact ⟨evs, callOf, decided, F, hes⟩

/-- **The next round's closed rounds** (see the file header): the earlier rounds' tokens, pending
ones issued again in this round, and this round's issued tokens, each recorded in `pre` (settled at
`a0`, the durable log after the seal) or never asking to commit, are settled at the audit's index
`a'` against the next round's pending transactions `ps'`. -/
theorem next_closed (rounds : List RoundNames) (γr : RoundNames) (ps ps' : List (Tok × TxnA))
    (a a0 a' : Nat) (I : GMap Tok Unit) (pre : List Rec) (post : List Tok)
    (ha : a ≤ a') (ha0 : a0 ≤ a')
    (hI : ∀ tok, (I !! tok).isSome → tok ∈ pre.map Rec.tok ∨ tok ∈ post)
    (hps' : ∀ r ∈ pre, r.out.known = false → r.t.writable = true → r.t.commit = true →
      r.tok ∈ ps'.map Prod.fst) :
    ([∗list] γ ∈ rounds, roundClosed (GF := GF) ps a γ) ∗ ghostMapAuth γr.iss 1 I ∗
      ([∗list] p ∈ ps, ghostMapElem γr.iss p.1 DFrac.discard ()) ∗ ([∗list] tok ∈ post, noCommit tok) ∗
      ([∗list] r ∈ pre, recSettled a0 r) ⊢
    [∗list] γ ∈ rounds ++ [γr], roundClosed ps' a' γ := by
  iintro ⟨Hcl, HI, #Hps, #Hpost, #Hpre⟩
  ihave #HS : (□ ∀ tok, ⌜(I !! tok).isSome⌝ → tokSettled (GF := GF) ps' a' tok) $$ []
  · imodintro
    iintro %tok %ht
    rcases hI tok ht with h | h
    · obtain ⟨r, hr, hrt⟩ := List.mem_map.1 h
      ihave Hr := BigSepL.bigSepL_mem (Φ := fun r : Rec => recSettled (GF := GF) a0 r) hr $$ Hpre
      rw [← hrt]
      unfold recSettled tokSettled
      icases Hr with (%Hu | #Hn | #Hd)
      · ileft; ipureintro; exact hps' r hr Hu.1 Hu.2.1 Hu.2.2
      · iright; ileft; iexact Hn
      · iright; iright; iapply commitDurLe_mono r.tok ha0 $$ Hd
    · unfold tokSettled
      iright; ileft
      iapply BigSepL.bigSepL_mem (Φ := fun tok : Tok => noCommit (GF := GF) tok) h $$ Hpost
  ihave %HpsI : ⌜∀ p ∈ ps, (I !! p.1).isSome⌝ $$ [HI]
  · iapply (pure_forall (PROP := IProp GF)).2; iintro %p
    by_cases hp : p ∈ ps
    · ihave Hpe := BigSepL.bigSepL_mem
        (Φ := fun p : Tok × TxnA => ghostMapElem (GF := GF) γr.iss p.1 DFrac.discard ()) hp $$ Hps
      ihave %Hl := ghost_map_lookup $$ HI Hpe
      ipureintro; intro _; exact Option.isSome_iff_exists.2 ⟨(), Hl⟩
    · ipureintro; intro h; exact absurd h hp
  iapply BigSepL.bigSepL_snoc.2
  isplitl [Hcl]
  · iapply BigSepL.bigSepL_impl $$ Hcl
    imodintro
    iintro %k %γ %_ Hc
    unfold roundClosed
    icases Hc with ⟨%I', HI', Hset⟩
    iexists I'
    iframe HI'
    iapply BigSepM.bigSepM_impl $$ Hset
    imodintro
    iintro %tok %u %_ #Hs
    unfold tokSettled
    icases Hs with (%Hp | #Hn | #Hd)
    · obtain ⟨p, hp, hpt⟩ := List.mem_map.1 Hp
      have hIp := HpsI p hp
      rw [hpt] at hIp
      ihave Hs := HS $$ %tok []
      · ipureintro; exact hIp
      iexact Hs
    · iright; ileft; iexact Hn
    · iright; iright; iapply commitDurLe_mono tok ha $$ Hd
  · unfold roundClosed
    iexists I
    iframe HI
    iapply BigSepM.bigSepM_forall_elim
    iintro %tok %u %hu
    iapply HS $$ %tok
    ipureintro; exact Option.isSome_iff_exists.2 ⟨u, hu⟩

/-- What the checker's clients hold between them, when the checker keeps `histOwn h ρ q`: nothing
(`q = 1`), or the rest `qg` of the handle. -/
def cliRest (h : Loc) (ρ : Nat) (q : Qp) : IProp GF :=
  iprop(⌜q = 1⌝ ∨ ∃ qg : Qp, ⌜qg + q = 1⌝ ∗ histOwn h ρ qg)

/-- One more client, given half of the checker's handle. -/
theorem cliRest_step (h : Loc) (ρ : Nat) (q : Qp) :
    cliRest (GF := GF) h ρ q ∗ histOwn h ρ q.half ⊢ cliRest h ρ q.half := by
  iintro ⟨Hr, Ho⟩
  unfold cliRest
  icases Hr with (%Hq | ⟨%qg, %Hg, Hg⟩)
  · iright; iexists q.half; iframe Ho; ipureintro; rw [Qp.half_add_half]; exact Hq
  · iright; iexists (qg + q.half)
    isplitr
    · ipureintro
      rw [show (qg + q.half) + q.half = qg + (q.half + q.half) from Subtype.ext (Rat.add_assoc _ _ _),
        Qp.half_add_half]
      exact Hg
    iapply (histOwn_split h ρ qg q.half).2
    iframe Hg Ho

/-- The clients done, the whole handle. -/
theorem cliRest_done (h : Loc) (ρ : Nat) (q : Qp) :
    cliRest (GF := GF) h ρ q ∗ histOwn h ρ q ⊢ histOwn h ρ 1 := by
  iintro ⟨Hr, Ho⟩
  unfold cliRest
  icases Hr with (%Hq | ⟨%qg, %Hg, Hg⟩)
  · subst Hq; iexact Ho
  · rw [← Hg]
    iapply (histOwn_split h ρ qg q).2
    iframe Hg Ho

end ghost

end bbolt_etcdapi
end EtcdGrove
end Perennial
