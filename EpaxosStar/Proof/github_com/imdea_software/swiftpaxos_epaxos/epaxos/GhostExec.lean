/-
The executor's ghost steps over `CSys` (the part `EpaxosStar/`'s own; as `Epaxos/`'s `GhostExec.lean` and
`GhostSimple.lean`'s executor steps): a component's start (`CStep.execSCC`), one command (`CStep.execCmd`,
whose first execution anywhere fires the op's escrow from the abstract state `S.kv`), an instance's end
(`CStep.instDone`) and the scan's `ExecedUpTo[q]` step (`CStep.execBump`). The executor's view is
replica `i`'s state (`repFragB`, unchanged), its component (`curFragB`) and its log and `ExecedUpTo`
(`exFragB`).

What a command's reply rests on (`slotFiredB`): the slot's op (its leader's proposal at the slot) has
fired with the output of the command against the replica's executed sequences (`lexecAt`, of which the
replica's store is the replay: `InvExec.storeOk`), from `exec_first`/`exec_again`.
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.epaxos.GhostStep
public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Code.CInv
public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Code.Kv

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos
variable [Perennial.github_com.imdea_software.swiftpaxos_epaxos.model.EpN]

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Net github_com.imdea_software.swiftpaxos_epaxos.kvs
open model model.ExecOrd

attribute [local instance] GooseGlobalGS.gooseInvGS

/-! ## The executor's view, from its fragments -/

/-- `x` is ready at replica state `σ` with log `log` (`CSys.ready`). -/
def readyAt (σ : RS) (log : List InstId) (x : InstId) : Prop :=
  ∃ w, σ.inst x = some w ∧ stCOMMITTED ≤ w.status ∧ w.cmds ≠ none ∧ x ∉ log

/-- `C` is a component the executor may start (`CSys.sccReady`, read off the fragments). -/
def sccReadyAt (σ : RS) (log : List InstId) (C : List InstId) : Prop :=
  C ≠ [] ∧ C.Nodup ∧ (∀ x ∈ C, readyAt σ log x) ∧
  (∀ x ∈ C, ∀ y, depEdge σ x y → y ∈ log ∨ y ∈ C) ∧
  (∀ x ∈ C, ∀ y ∈ C, x = y ∨ Relation.TransGen (fun a b => depEdge σ a b ∧ a ∈ C ∧ b ∈ C) x y)

theorem sccReady_of (S : CSys) (i : Nat) (C : List InstId)
    (h : sccReadyAt (S.core.rs i) (S.execLog i) C) : S.sccReady i C := h

/-- Replica `i`'s executed sequence of key `k` (`CSys.lexec`), read off the fragments. -/
def lexecAt (σ : RS) (log cur : List InstId) (idx : Nat) (k : w64) : List (Slot × WCmd) :=
  CSys.slotsOn σ log k ++ (match cur with
    | [] => []
    | y :: _ => (CSys.slotsOn σ [y] k).filter (fun e => e.1.2 < idx))

theorem lexecAt_eq (S : CSys) (i : Nat) :
    lexecAt (S.core.rs i) (S.execLog i) (S.execCur i) (S.execIdx i) = S.lexec i := by
  funext k; unfold lexecAt CSys.lexec CSys.curSlots; cases S.execCur i <;> rfl

/-- The `ExecedUpTo` list after the scan's step at `q`. -/
theorem eutOf_bump (S : CSys) (i q : Nat) (hq : q < nR) :
    eutOf { S with execedUpTo := upd S.execedUpTo i (upd (S.execedUpTo i) q (S.execedUpTo i q + 1)) } i =
      (eutOf S i).set q (S.execedUpTo i q + 1) := by
  unfold eutOf
  apply List.ext_getElem?
  intro n
  simp only [upd_same, List.getElem?_set, List.getElem?_map, List.length_map, List.length_range]
  by_cases hn : n < nR
  · rw [List.getElem?_range hn]
    by_cases e : q = n
    · subst e; simp [hn, upd]
    · simp [e, upd, Ne.symm e]
  · rw [List.getElem?_eq_none (by simp; omega)]
    by_cases e : q = n
    · omega
    · simp [e]

theorem eutOf_get (S : CSys) (i q : Nat) (hq : q < nR) : (eutOf S i)[q]? = some (S.execedUpTo i q) := by
  simp [eutOf, hq]

/-! ## The command step's outcome (pure) -/

/-- `outOf` reads only the last writes of the keys the command touches. -/
theorem outOf_congr_lp {G G' : w64 → List (Slot × WCmd)} (c : WCmd)
    (h : ∀ k, CSys.touches c k → CSys.lastPut (G k) = CSys.lastPut (G' k)) :
    CSys.outOf G c = CSys.outOf G' c := by
  unfold CSys.outOf
  by_cases hg : c.op = opGET
  · simp only [hg, if_true, h c.key (Or.inl rfl)]
  · by_cases hs : c.op = opSCAN
    · rw [if_neg hg, if_neg hg, if_pos hs, if_pos hs]
      have key : ∀ l : List w64, (∀ k ∈ l, CSys.touches c k) →
          l.filterMap (fun k => CSys.lastPut (G k)) = l.filterMap (fun k => CSys.lastPut (G' k)) := by
        intro l hl
        induction l with
        | nil => rfl
        | cons a l ih =>
          simp only [List.filterMap_cons, h a (hl a (List.mem_cons_self ..)),
            ih (fun k hk => hl k (List.mem_cons_of_mem _ hk))]
      rw [key _ (fun k hk => Or.inr ⟨hs, hk⟩)]
    · simp only [hg, hs, if_false]

theorem inPre_rangeOk (inp : KvI) (h : inPre inp) : inpRangeOk inp := by
  cases inp with
  | get k => trivial
  | put k v => trivial
  | scan k n => simp only [inPre] at h; simp only [inpRangeOk]; omega

theorem kv_step_det (σ : w64 → Option (List w8)) (inp : KvsInput (List w8))
    (σ1 σ2 : w64 → Option (List w8)) (o1 o2 : KvsOutput (List w8))
    (h1 : (kvScan w8).step σ inp σ1 o1) (h2 : (kvScan w8).step σ inp σ2 o2) :
    σ1 = σ2 ∧ o1 = o2 := by
  cases inp <;> simp_all [kvScan]

/-- **The outcome of command `idx` of instance `x`** at replica `i`: nothing fires (the slot is NONE,
or was executed before: then its op fired with the output against `i`'s executed sequences), or the
slot's op `p` (a client op of the invariant's) fires here, for the first time, with that output, by
the key-value model's step. -/
theorem exec_out (hI : ∀ T : Sys WCmd, Reachable T → Inv T) {S : CSys} (hR : CReachable S)
    {i : Nat} {x : InstId} {rest : List InstId} {w : InstRec WCmd} {idx : Nat} {c : WCmd}
    (hi : i < nR) (hcur : S.execCur i = x :: rest) (hw : (S.core.rs i).inst x = some w)
    (hidef : S.execIdx i = idx) (hcdef : (w.cmds.getD []).getD idx default = c)
    (hidx : idx < (w.cmds.getD []).length) :
    ((S.execCmd i x w).kv = S.kv ∧ (S.execCmd i x w).fired = S.fired ∧
      (c.op ≠ opNONE → ∀ p, S.slotOp (x, idx) = some p →
        S.fired p.cid = some (CSys.outOf (S.lexec i) c))) ∨
    (c.op ≠ opNONE ∧ ∃ p, S.slotOp (x, idx) = some p ∧ p.cmd = c ∧ (x.q, p) ∈ S.ops ∧
      S.fired p.cid = none ∧
      (S.execCmd i x w).fired = upd S.fired p.cid (some (CSys.outOf (S.lexec i) c)) ∧
      ∀ inp, c = cmdOf inp → inpRangeOk inp →
        (kvScan w8).step S.kv inp (S.execCmd i x w).kv (CSys.outOf (S.lexec i) c)) := by
  have hC := ExecOrd.cInv_reachable hI hR
  have hX := hC.2
  have h0 : PH S := PH.of ⟨fun T hT => (hI T hT).agreement, fun T hT => (hI T hT).visibility⟩ hR.core
  obtain ⟨-, -, -, egex, efir, -⟩ := execCmd_shape S i x w idx c hidef hcdef
  have hkv0 : ¬ Fire S x idx c → (S.execCmd i x w).kv = S.kv := fun h => by
    funext k; unfold CSys.kv; rw [egex, if_neg h]
  by_cases hn : c.op = opNONE
  · have hF : ¬ Fire S x idx c := fun h => h.1 hn
    exact Or.inl ⟨hkv0 hF, by rw [efir, if_neg hF], fun h => absurd hn h⟩
  by_cases hg : ((x, idx), c) ∈ S.gexec c.key
  · have hF : ¬ Fire S x idx c := fun h => h.2 hg
    refine Or.inl ⟨hkv0 hF, by rw [efir, if_neg hF], fun _ p hp => ?_⟩
    obtain ⟨A, B⟩ := exec_again h0 hX hi hcur hw hidef hcdef hidx hn hg
    rw [B p hp]
    congr 1
    apply outOf_congr_lp
    intro k hk
    obtain ⟨pre, post, hgk, hwr⟩ := A k hk
    rw [before_split hX k pre post _ hgk, lastPut_writes, hwr, ← lastPut_writes]
  · have hF : Fire S x idx c := ⟨hn, hg⟩
    obtain ⟨hcvx, hcmdi, p, hp, hpc⟩ := slot_info h0 hX hi hcur hw hcdef hidx hn
    have hout : CSys.outOf S.gexec c = CSys.outOf (S.lexec i) c := by
      apply outOf_congr_lp
      intro k hk
      rw [lastPut_writes, exec_first h0 hX hi hcur hw hidef hcdef hidx hn hg k hk, ← lastPut_writes]
    have hown : ∃ ps, S.owner x = some ps ∧ p ∈ ps := by
      unfold CSys.slotOp at hp
      cases ho : S.owner x with
      | none => rw [ho] at hp; cases hp
      | some ps => rw [ho] at hp; exact ⟨ps, rfl, List.mem_of_getElem? hp⟩
    obtain ⟨ps, hps, hpm⟩ := hown
    have hops : (x.q, p) ∈ S.ops := hX.ownerOps x ps hps p hpm
    have hE : ∀ k2 e2, e2 ∈ S.gexec k2 → e2.1 = (x, idx) → False := by
      intro k2 e2 hm2 he
      obtain ⟨-, -, d3, -, v, hv, hvc⟩ := hX.gEntry k2 e2 hm2
      rw [he] at hv hvc
      have := h0.uniq hv hcvx
      subst this
      simp only at hvc
      rw [hcmdi] at hvc
      have hc2 : e2.2 = c := (Option.some.inj hvc).symm
      have he' : e2 = ((x, idx), c) := by
        obtain ⟨a, b⟩ := e2; simp only at he hc2; subst he hc2; rfl
      subst he'
      exact hg (d3 c.key (Or.inl rfl))
    have hnone : S.fired p.cid = none := by
      cases hfp : S.fired p.cid with
      | none => rfl
      | some o =>
        exfalso
        obtain ⟨e2, p2, hm2, hs2, hc2, -⟩ := (hX.firedOk p.cid o).mp hfp
        by_cases he : e2.1 = (x, idx)
        · exact hE _ e2 hm2 he
        · obtain ⟨-, hn2, -, -, v, hv, hvc⟩ := hX.gEntry _ e2 hm2
          rcases hX.tokSlot (x, idx) e2.1 p p2 (Ne.symm he) hp hs2 hc2.symm with h | h
          · exact not_dead h0 hcvx hcmdi hn h
          · exact not_dead h0 hv hvc hn2 h
    have hfire : (S.execCmd i x w).kv = (S.fire ((x, idx), c)).kv := by
      funext k; unfold CSys.kv; rw [egex, if_pos hF]
      simp only [CSys.fire, hg, if_false, hp]
    refine Or.inr ⟨hn, p, hp, hpc, hops, hnone, ?_, fun inp hcmd hval => ?_⟩
    · rw [efir, if_pos hF, hp, hout]
    · rw [hfire, ← hout]
      exact fire_kv_step' S ((x, idx), c) inp hcmd hval hg

section ghost
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [GoGlobalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS .hasLC GF] [π : NetProtoGS]
variable [EpCfg]

/-- What a command's reply rests on: unless the command is NONE, if its instance's record holds its
leader's proposals, the slot's proposal `p` has fired with output `o`. -/
def slotFiredB (γ : EpNames) (w : InstRec WCmd) (idx : Nat) (c : WCmd) (o : KvO) : IProp GF :=
  if c.op = opNONE then iprop(True) else
    match w.lb.bind (·.clientProposals) with
    | some ps => (match ps[idx]? with
      | some p => fired γ p.cid o
      | none => iprop(True))
    | none => iprop(True)

theorem slotFiredB_map (γ : EpNames) (w : InstRec WCmd) (idx : Nat) (c : WCmd) (o : KvO)
    (F : GMap Nat KvO) (hF : ∀ ps p, c.op ≠ opNONE → w.lb.bind (·.clientProposals) = some ps →
      ps[idx]? = some p → F.lookup p.cid = some o) :
    ([∗map] cid ↦ o ∈ F, fired (GF := GF) γ cid o) ⊢
      ([∗map] cid ↦ o ∈ F, fired γ cid o) ∗ slotFiredB γ w idx c o := by
  unfold slotFiredB
  split
  · iintro H; iframe H
  rename_i hn
  split
  · rename_i ps hps
    split
    · rename_i p hp
      iintro H
      ihave ⟨#Hfo, Hcl⟩ := (BigSepM.bigSepM_lookup_acc (hF ps p hn hps hp)).1 $$ H
      ihave H := Hcl $$ Hfo
      iframe H Hfo
    · iintro H; iframe H
  · iintro H; iframe H

theorem slotFiredB_one (γ : EpNames) (w : InstRec WCmd) (idx : Nat) (c : WCmd) (o : KvO)
    (p0 : Proposal WCmd) (hp0 : ∀ ps p, w.lb.bind (·.clientProposals) = some ps → ps[idx]? = some p →
      p.cid = p0.cid) :
    fired (GF := GF) γ p0.cid o ⊢ slotFiredB γ w idx c o := by
  unfold slotFiredB
  split
  · iintro -; ipureintro; trivial
  split
  · rename_i ps hps
    split
    · rename_i p hp
      rw [hp0 ps p hps hp]
    · iintro -; ipureintro; trivial
  · iintro -; ipureintro; trivial

/-- **The executor's ghost step** (the authority's part): the replica's state is read, its component,
log and `ExecedUpTo` move with the authority; nothing else of the replica's tracked changes. -/
theorem ghost_execB (γ : EpNames) (S S' : CSys) (i : Nat) (σ : RS) (cur : List InstId) (idx : Nat)
    (log : List InstId) (eut : List Int) (hi : i < nR)
    (hcore : S'.core = S.core) (hob : S'.outbox = S.outbox) (hch : S'.proposeChan = S.proposeChan)
    (hoth : ∀ j, j ≠ i → S'.execCur j = S.execCur j ∧ S'.execIdx j = S.execIdx j ∧
      S'.execLog j = S.execLog j ∧ S'.execedUpTo j = S.execedUpTo j) :
    sysAuthB (GF := GF) γ S -∗ repFragB γ i σ -∗ curFragB γ i cur idx -∗ exFragB γ i log eut ==∗
      ⌜S.core.rs i = σ ∧ S.execCur i = cur ∧ S.execIdx i = idx ∧ S.execLog i = log ∧ eutOf S i = eut⌝ ∗
      sysAuthB γ S' ∗ repFragB γ i σ ∗ curFragB γ i (S'.execCur i) (S'.execIdx i) ∗
      exFragB γ i (S'.execLog i) (eutOf S' i) := by
  iintro Ha Hf Hc He
  ihave ⟨Hi, Hclose⟩ := sysAuthB_acc γ S i hi $$ Ha
  ihave %hσ := rep_agree γ S i σ $$ Hi Hf
  iunfold sysAuthRepB at Hi
  icases Hi with ⟨HL, Hob, Hcu, Hch, Hex⟩
  iunfold curFragB at Hc
  icases Hc with ⟨-, Hc⟩
  iunfold exFragB at He
  icases He with ⟨-, He⟩
  ihave %hc := gvar_agree _ _ _ $$ Hcu Hc
  ihave %he := gvar_agree _ _ _ $$ Hex He
  imod gvar_update _ _ _ (S'.execCur i, S'.execIdx i) $$ Hcu Hc with ⟨Hcu, Hc⟩
  imod gvar_update _ _ _ (S'.execLog i, eutOf S' i) $$ Hex He with ⟨Hex, He⟩
  imodintro
  isplitr
  · ipureintro
    exact ⟨hσ, (Prod.mk.inj hc).1, (Prod.mk.inj hc).2, (Prod.mk.inj he).1, (Prod.mk.inj he).2⟩
  isplitl [Hclose HL Hob Hcu Hch Hex]
  · iapply Hclose $$ %S' %(fun j hj => ⟨by rw [hcore], by rw [hob], (hoth j hj).1, (hoth j hj).2.1,
      by rw [hch], (hoth j hj).2.2.1, (hoth j hj).2.2.2⟩)
    iunfold sysAuthRepB
    rw [hcore, hob, hch]
    iframe
  iframe Hf
  isplitl [Hc]
  · iunfold curFragB
    isplitr; · ipureintro; exact hi
    iexact Hc
  iunfold exFragB
  isplitr; · ipureintro; exact hi
  iexact He

/-- **An executor step that fires nothing** (the invariant's part): `hstep` gives the code-level step
of the invariant's system, which keeps the streams, the abstract state, the fired outputs and the ops. -/
theorem ep_execB (γ : EpNames) (N : Namespace) (E : CoPset) (i : Nat) (σ : RS) (cur cur' : List InstId)
    (idx idx' : Nat) (log log' : List InstId) (eut eut' : List Int) (hE : ↑N ⊆ E) (hi : i < nR)
    (hstep : ∀ S : CSys, CReachable S → S.core.rs i = σ → S.execCur i = cur → S.execIdx i = idx →
      S.execLog i = log → eutOf S i = eut →
      ∃ S', CStep S S' ∧ S'.core = S.core ∧ S'.outbox = S.outbox ∧ S'.proposeChan = S.proposeChan ∧
        S'.gexec = S.gexec ∧ S'.fired = S.fired ∧ S'.ops = S.ops ∧
        (∀ j, j ≠ i → S'.execCur j = S.execCur j ∧ S'.execIdx j = S.execIdx j ∧
          S'.execLog j = S.execLog j ∧ S'.execedUpTo j = S.execedUpTo j) ∧
        S'.execCur i = cur' ∧ S'.execIdx i = idx' ∧ S'.execLog i = log' ∧ eutOf S' i = eut') :
    ⊢ inv N (epInvB (GF := GF) γ) -∗ repFragB γ i σ -∗ curFragB γ i cur idx -∗ exFragB γ i log eut -∗
      £ 1 ={E}=∗ repFragB γ i σ ∗ curFragB γ i cur' idx' ∗ exFragB γ i log' eut' := by
  iintro #Hinv Hf Hc He Hlc
  iinv Hinv with Hi Hclose
  imod lc_fupd_elim_later (E := E \ ↑N) $$ Hlc Hi with Hi
  iunfold epInvB at Hi
  icases Hi with ⟨%S, Ha, %hR, Hkv, Hfired, Hn, Hops⟩
  ihave %hpre : ⌜S.core.rs i = σ ∧ S.execCur i = cur ∧ S.execIdx i = idx ∧ S.execLog i = log ∧
      eutOf S i = eut⌝ $$ [Ha Hf Hc He]
  · ihave ⟨Hi, -⟩ := sysAuthB_acc γ S i hi $$ Ha
    ihave %hσ := rep_agree γ S i σ $$ Hi Hf
    iunfold sysAuthRepB at Hi
    icases Hi with ⟨-, -, Hcu, -, Hex⟩
    iunfold curFragB at Hc
    icases Hc with ⟨-, Hc⟩
    iunfold exFragB at He
    icases He with ⟨-, He⟩
    ihave %hc := gvar_agree _ _ _ $$ Hcu Hc
    ihave %he := gvar_agree _ _ _ $$ Hex He
    ipureintro
    exact ⟨hσ, (Prod.mk.inj hc).1, (Prod.mk.inj hc).2, (Prod.mk.inj he).1, (Prod.mk.inj he).2⟩
  obtain ⟨S', hs, ecore, eob, ech, egex, efd, eops, eoth, ec, ei, el, ee⟩ :=
    hstep S hR hpre.1 hpre.2.1 hpre.2.2.1 hpre.2.2.2.1 hpre.2.2.2.2
  imod ghost_execB γ S S' i σ cur idx log eut hi ecore eob ech eoth $$ Ha Hf Hc He
    with ⟨-, Ha, Hf, Hc, He⟩
  imod Hclose $$ [Ha Hkv Hfired Hn Hops] with -
  · inext
    iunfold epInvB
    iexists S'
    iframe Ha
    isplitr; · ipureintro; exact creachable_step hR hs
    rw [show S'.kv = S.kv by unfold CSys.kv; rw [egex], efd, eops,
      netInvB_congr_iff γ (netOk_congr (S := S) (S' := S') (by rw [ecore]) eob)]
    iframe
  imodintro
  rw [ec, ei, el, ee]
  iframe

/-- **The executor starts component `C`** (`CStep.execSCC`; `sort.Sort` leaves it in `sccSort` order). -/
theorem ep_execSCCB (γ : EpNames) (N : Namespace) (E : CoPset) (i : Nat) (σ : RS) (log : List InstId)
    (eut : List Int) (C : List InstId) (hE : ↑N ⊆ E) (hi : i < nR) (hC : sccReadyAt σ log C) :
    ⊢ inv N (epInvB (GF := GF) γ) -∗ repFragB γ i σ -∗ curFragB γ i [] 0 -∗ exFragB γ i log eut -∗
      £ 1 ={E}=∗ repFragB γ i σ ∗ curFragB γ i (sccSort σ C) 0 ∗ exFragB γ i log eut :=
  ep_execB γ N E i σ [] _ 0 0 log log eut eut hE hi (fun S _ hσ hc _ hl he => by
    subst hσ hl he
    refine ⟨S.startSCC i C, CStep.execSCC S i C hi hc (sccReady_of S i C hC), rfl, rfl, rfl, rfl, rfl,
      rfl, fun j hj => ?_, by simp [CSys.startSCC], by simp [CSys.startSCC], rfl, rfl⟩
    simp [CSys.startSCC, upd_other _ _ _ _ hj])

/-- **The executor ends instance `x`** (all its commands run; `w.Status = EXECUTED`: `x` joins the
log; `CStep.instDone`). -/
theorem ep_instDoneB (γ : EpNames) (N : Namespace) (E : CoPset) (i : Nat) (σ : RS) (x : InstId)
    (rest : List InstId) (w : InstRec WCmd) (log : List InstId) (eut : List Int) (hE : ↑N ⊆ E)
    (hi : i < nR) (hw : σ.inst x = some w) :
    ⊢ inv N (epInvB (GF := GF) γ) -∗ repFragB γ i σ -∗ curFragB γ i (x :: rest) (w.cmds.getD []).length -∗
      exFragB γ i log eut -∗ £ 1 ={E}=∗
      repFragB γ i σ ∗ curFragB γ i rest 0 ∗ exFragB γ i (log ++ [x]) eut :=
  ep_execB γ N E i σ _ _ _ 0 log _ eut eut hE hi (fun S _ hσ hc hidx hl he => by
    subst hσ hl he
    refine ⟨S.instDone i x rest, CStep.instDone S i x rest w hi hc hw hidx, rfl, rfl, rfl, rfl, rfl,
      rfl, fun j hj => ?_, by simp [CSys.instDone], by simp [CSys.instDone],
      by simp [CSys.instDone], rfl⟩
    simp [CSys.instDone, upd_other _ _ _ _ hj])

/-- **The executor's scan moves `ExecedUpTo[q]`** over an executed instance (`CStep.execBump`). -/
theorem ep_execBumpB (γ : EpNames) (N : Namespace) (E : CoPset) (i : Nat) (σ : RS) (cur : List InstId)
    (idx : Nat) (log : List InstId) (eut : List Int) (q : Nat) (e : Int) (hE : ↑N ⊆ E) (hi : i < nR)
    (hq : q < nR) (he : eut[q]? = some e) (hlog : (⟨q, (e + 1).toNat⟩ : InstId) ∈ log) :
    ⊢ inv N (epInvB (GF := GF) γ) -∗ repFragB γ i σ -∗ curFragB γ i cur idx -∗ exFragB γ i log eut -∗
      £ 1 ={E}=∗ repFragB γ i σ ∗ curFragB γ i cur idx ∗ exFragB γ i log (eut.set q (e + 1)) :=
  ep_execB γ N E i σ cur cur idx idx log log eut _ hE hi (fun S _ hσ hc hidx hl heut => by
    have hev : S.execedUpTo i q = e := by
      rw [← heut, eutOf_get S i q hq] at he; exact Option.some.inj he
    subst hl heut
    refine ⟨_, CStep.execBump S i q hi hq (by rw [hev]; exact hlog), rfl, rfl, rfl, rfl, rfl, rfl,
      fun j hj => ⟨rfl, rfl, rfl, by simp [upd_other _ _ _ _ hj]⟩, hc, hidx, rfl, ?_⟩
    rw [eutOf_bump S i q hq, hev])

/-- A fact hidden from `simp [*]` (`iinv`'s side-condition solver). -/
@[irreducible] def hideP (P : Prop) : Prop := P

/-- **One iteration of the executor's per-command loop** (`CStep.execCmd`): command `idx` of instance
`x` (record `w`). If its slot is executed here for the first time anywhere, its op linearizes: the
escrow fires from `S.kv` (`escrow_fire`, the second credit; `fire_kv_step'`, `kv_step_det`), hence the
mask with the escrows and the clients' namespace. Either way the slot's op has fired with the command's
output against the replica's executed sequences (`slotFiredB`). -/
theorem ep_execCmdB (hI : ∀ T : Sys WCmd, Reachable T → Inv T) (γ : EpNames) (N : Namespace)
    (E : CoPset) (i : Nat) (σ : RS) (x : InstId) (rest : List InstId) (w : InstRec WCmd) (idx : Nat)
    (log : List InstId) (eut : List Int)
    (hE : ↑N ⊆ E) (hEe : ↑escrowN ⊆ E) (hEc : ⊤ \ epEop ⊆ E)
    (hNe : (↑N : CoPset) ## ↑escrowN) (hNc : (↑N : CoPset) ⊆ epEop) (hi : i < nR)
    (hw : σ.inst x = some w) (hidx : idx < (w.cmds.getD []).length) :
    ⊢ inv N (epInvB (GF := GF) γ) -∗ repFragB γ i σ -∗ curFragB γ i (x :: rest) idx -∗
      exFragB γ i log eut -∗ £ 2 ={E}=∗
      repFragB γ i σ ∗ curFragB γ i (x :: rest) (idx + 1) ∗ exFragB γ i log eut ∗
      slotFiredB γ w idx ((w.cmds.getD []).getD idx default)
        (CSys.outOf (lexecAt σ log (x :: rest) idx) ((w.cmds.getD []).getD idx default)) := by
  obtain ⟨c, hcdef⟩ : ∃ c, (w.cmds.getD []).getD idx default = c := ⟨_, rfl⟩
  rw [hcdef]
  iintro #Hinv Hf Hc He Hlc
  icases Hlc with ⟨Hlc1, Hlc2⟩
  have hk : hideP (σ.inst x = some w ∧ idx < (w.cmds.getD []).length ∧ ↑escrowN ⊆ E ∧
      (↑N : CoPset) ## ↑escrowN) := by
    unfold hideP; exact ⟨hw, hidx, hEe, hNe⟩
  clear hw hidx hEe hNe
  iinv Hinv with Hi Hclose
  obtain ⟨hw, hidx, hEe, hNe⟩ : σ.inst x = some w ∧ idx < (w.cmds.getD []).length ∧
      ↑escrowN ⊆ E ∧ (↑N : CoPset) ## ↑escrowN := by
    unfold hideP at hk; exact hk
  imod lc_fupd_elim_later (E := E \ ↑N) $$ Hlc1 Hi with Hi
  iunfold epInvB at Hi
  icases Hi with ⟨%S, Ha, %hR, Hkv, ⟨%F, HF, %hF, Hfm⟩, Hn, Hops⟩
  let S' := S.execCmd i x w
  obtain ⟨ecore, -, eidx, -, -, eob, eops, ech, -, elog, ecur, eeu⟩ :=
    execCmd_shape S i x w (S.execIdx i) ((w.cmds.getD []).getD (S.execIdx i) default) rfl rfl
  imod ghost_execB γ S S' i σ (x :: rest) idx log eut hi ecore eob ech
    (fun j hj => ⟨by rw [ecur], by rw [eidx, upd_other _ _ _ _ hj], by rw [elog], by rw [eeu]⟩)
    $$ Ha Hf Hc He with ⟨%hpre, Ha, Hf, Hc, He⟩
  obtain ⟨hσ, hcur, hidef, hlog, heut⟩ := hpre
  subst hσ hlog heut
  have hs : CStep S S' := CStep.execCmd S i x rest w hi hcur hw (by rw [hidef]; exact hidx)
  have hR' := creachable_step hR hs
  have hlx : lexecAt (S.core.rs i) (S.execLog i) (x :: rest) idx = S.lexec i := by
    rw [← hcur, ← hidef]; exact lexecAt_eq S i
  rw [hlx]
  have hC := ExecOrd.cInv_reachable hI hR
  -- the reply's op, if any, is the slot's
  have hslotop : ∀ ps p, w.lb.bind (·.clientProposals) = some ps → ps[idx]? = some p →
      S.slotOp (x, idx) = some p := by
    intro ps p hps hp
    cases hlb : w.lb with
    | none => rw [hlb] at hps; cases hps
    | some lb =>
      rw [hlb] at hps
      obtain ⟨-, ho⟩ := hC.2.ownerLb i x w lb ps hw hlb hps
      simp [CSys.slotOp, ho, hp]
  have hS'cur : S'.execCur i = x :: rest ∧ S'.execIdx i = idx + 1 ∧ S'.execLog i = S.execLog i ∧
      eutOf S' i = eutOf S i := by
    refine ⟨by rw [ecur, hcur], by rw [eidx, hidef]; simp, by rw [elog], ?_⟩
    unfold eutOf; rw [eeu]
  rw [hS'cur.1, hS'cur.2.1, hS'cur.2.2.1, hS'cur.2.2.2]
  rcases exec_out hI hR hi hcur hw hidef hcdef hidx with ⟨hkv, hfd, hrp⟩ |
    ⟨hn, p, hp, hpc, hops, hnone, hfd, hstep⟩
  · -- nothing fired: the reply's witness, if any, is in the fired map
    ihave ⟨Hfm, Hrep⟩ := slotFiredB_map γ w idx c (CSys.outOf (S.lexec i) c) F
      (fun ps p hn hps hp => by rw [hF]; exact hrp hn p (hslotop ps p hps hp)) $$ Hfm
    imod Hclose $$ [Ha Hkv HF Hfm Hn Hops] with -
    · inext
      iunfold epInvB
      iexists S'
      iframe Ha
      isplitr; · ipureintro; exact hR'
      rw [hkv, hfd, eops, netInvB_congr_iff γ (netOk_congr (S := S) (S' := S') (by rw [ecore]) eob)]
      iframe Hkv Hn Hops
      iexists F
      iframe HF
      isplitr; · ipureintro; exact hF
      iexact Hfm
    imodintro
    iframe
  · -- the slot's op fires here
    ihave ⟨⟨Hfr, %cc, %inp, #Hcc, %hcmd⟩, Hops⟩ := BigSepL.bigSepL_mem_acc hops $$ Hops
    have hFn : F.lookup p.cid = none := by rw [hF]; exact hnone
    have hEe' : ↑escrowN ⊆ E \ ↑N := fun q hq =>
      CoPset.in_diff.2 ⟨hEe q hq, fun h => hNe q ⟨h, hq⟩⟩
    have hEc' : ⊤ \ epEop ⊆ E \ ↑N := fun q hq =>
      CoPset.in_diff.2 ⟨hEc q hq, fun h => (CoPset.in_diff.1 hq).2 (hNc q h)⟩
    ihave %hpre : ⌜inPre inp⌝ $$ [Hcc]
    · iunfold clientConn at Hcc; icases Hcc with ⟨%h, -⟩; ipureintro; exact h
    imod escrow_fire γ (E \ ↑N) p.cid cc inp S.kv F hEe' hEc' hFn $$ Hcc HF Hkv Hlc2
      with ⟨%σ', %o', %hst, Hkv, HF, Hfo⟩
    have hc' : c = cmdOf inp := by rw [← hpc]; exact hcmd
    obtain ⟨rfl, rfl⟩ := kv_step_det S.kv inp _ _ _ _ hst (hstep inp hc' (inPre_rangeOk inp hpre))
    ihave #Hfo := (fired_persistent γ p.cid _).persistent $$ Hfo
    ihave Hops := Hops $$ [Hfr]
    · iframe Hfr
      iexists cc, inp
      iframe Hcc
      ipureintro; exact hcmd
    imod Hclose $$ [Ha Hkv HF Hfm Hn Hops] with -
    · inext
      iunfold epInvB
      iexists S'
      iframe Ha
      isplitr; · ipureintro; exact hR'
      iframe Hkv
      rw [eops, netInvB_congr_iff γ (netOk_congr (S := S) (S' := S') (by rw [ecore]) eob)]
      iframe Hn Hops
      iexists F.insert p.cid (CSys.outOf (S.lexec i) c)
      iframe HF
      isplitr
      · ipureintro
        intro cid
        rw [hfd, upd_apply]
        by_cases e : cid = p.cid
        · subst e; rw [if_pos rfl]; exact GMap.lookup_insert F _ _
        · rw [if_neg e, GMap.lookup_insert_ne F _ (Ne.symm e)]; exact hF cid
      iapply (BigSepM.bigSepM_insert (show get? F p.cid = none from hFn)).2
      iframe Hfo Hfm
    imodintro
    iframe Hf Hc He
    iapply slotFiredB_one γ w idx c _ p (fun ps p' hps hp' => by
      have := hslotop ps p' hps hp'; rw [hp] at this; cases this; rfl) $$ Hfo

end ghost

end Perennial.github_com.imdea_software.swiftpaxos_epaxos
