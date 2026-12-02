/-
The epaxos package's ghost-state library over EPaxos*'s model (the part `EpaxosStar/`'s own; as
`Epaxos/`'s `GhostLib.lean`, for the new records; notes/epaxos-optimized-quorum-plan.md §12.3, B3):

* `Pos.Countable` instances for the model's records over a countable command type (`InstId`,
  `Proposal`, the messages, `Reg`, `LbRec`, `InstRec`, `Msg`), what the standard ghost libraries store;
* an injective encoding of a replica's protocol state `RState WCmd` (not countable: it has functions
  with infinite domains) into the functions `Pos → DiscreteO Pos`: `encRS`;
* a fractional mono-list of `RState WCmd`s over that encoding (`rsAuth`, `rsLb`, `rsIdx`), the replicas'
  fragments;
* `allocFun` (finitely many names by index).
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Interface.Client
public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Code.CInv

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Net github_com.imdea_software.swiftpaxos_epaxos.kvs
open ORA MonoList

attribute [local instance] GooseGlobalGS.gooseInvGS

namespace model

/-! ## Countable instances -/

section countable
variable {C : Type} [Pos.Countable C]

instance instId_countable : Pos.Countable InstId :=
  .ofInjective (fun x => Pos.Countable.encode (x.q, x.i)) (by
    intro a b h; have h' := Pos.encode_inj h; cases a; cases b; simp_all)

instance proposal_countable : Pos.Countable (Proposal C) :=
  .ofInjective (fun x => Pos.Countable.encode (x.cid, x.cmd)) (by
    intro a b h; have h' := Pos.encode_inj h; cases a; cases b; simp_all)

instance prepare_countable : Pos.Countable Prepare :=
  .ofInjective (fun x => Pos.Countable.encode (x.leaderId, x.x, x.ballot)) (by
    intro a b h; have h' := Pos.encode_inj h; cases a; cases b; simp_all)

instance prepareReply_countable : Pos.Countable (PrepareReply C) :=
  .ofInjective (fun x => Pos.Countable.encode (x.acceptorId, x.x, x.ballot, x.vballot, x.status,
      x.command, x.seq, x.deps, x.initSeq, x.initDeps)) (by
    intro a b h; have h' := Pos.encode_inj h; cases a; cases b; simp_all)

instance preAccept_countable : Pos.Countable (PreAccept C) :=
  .ofInjective (fun x => Pos.Countable.encode (x.leaderId, x.x, x.ballot, x.command, x.seq, x.deps)) (by
    intro a b h; have h' := Pos.encode_inj h; cases a; cases b; simp_all)

instance preAcceptReply_countable : Pos.Countable PreAcceptReply :=
  .ofInjective (fun x => Pos.Countable.encode (x.x, x.ballot, x.vballot, x.seq, x.deps, x.status)) (by
    intro a b h; have h' := Pos.encode_inj h; cases a; cases b; simp_all)

instance accept_countable : Pos.Countable (Accept C) :=
  .ofInjective (fun x => Pos.Countable.encode (x.leaderId, x.x, x.ballot, x.command, x.seq, x.deps)) (by
    intro a b h; have h' := Pos.encode_inj h; cases a; cases b; simp_all)

instance acceptReply_countable : Pos.Countable AcceptReply :=
  .ofInjective (fun x => Pos.Countable.encode (x.x, x.ballot)) (by
    intro a b h; have h' := Pos.encode_inj h; cases a; cases b; simp_all)

instance validateOK_countable : Pos.Countable ValidateOK :=
  .ofInjective (fun x => Pos.Countable.encode (x.acceptorId, x.x, x.ballot, x.inv)) (by
    intro a b h; have h' := Pos.encode_inj h; cases a; cases b; simp_all)

instance waiting_countable : Pos.Countable Waiting :=
  .ofInjective (fun x => Pos.Countable.encode (x.x, x.k)) (by
    intro a b h; have h' := Pos.encode_inj h; cases a; cases b; simp_all)

/-- A message as a sum (its constructor, its record). -/
def Msg.tup : Msg C → Prepare ⊕ PrepareReply C ⊕ PreAccept C ⊕ PreAcceptReply ⊕ Accept C ⊕
    AcceptReply ⊕ Accept C ⊕ Accept C ⊕ ValidateOK ⊕ Waiting
  | .prepare m => .inl m
  | .prepareReply m => .inr (.inl m)
  | .preAccept m => .inr (.inr (.inl m))
  | .preAcceptReply m => .inr (.inr (.inr (.inl m)))
  | .accept m => .inr (.inr (.inr (.inr (.inl m))))
  | .acceptReply m => .inr (.inr (.inr (.inr (.inr (.inl m)))))
  | .commit m => .inr (.inr (.inr (.inr (.inr (.inr (.inl m))))))
  | .validate m => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl m)))))))
  | .validateOK m => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl m))))))))
  | .waiting m => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr m))))))))

theorem Msg.tup_inj (a b : Msg C) (h : a.tup = b.tup) : a = b := by
  cases a <;> cases b <;> simp_all [Msg.tup]

instance msg_countable : Pos.Countable (Msg C) :=
  .ofInjective (fun m => Pos.Countable.encode m.tup) (fun a b h => Msg.tup_inj a b (Pos.encode_inj h))

instance reg_countable : Pos.Countable (Reg C) :=
  .ofInjective (fun x => Pos.Countable.encode (x.x, x.c, x.seq)) (by
    intro a b h; have h' := Pos.encode_inj h; cases a; cases b; simp_all)

def LbRec.tup (l : LbRec C) :=
  (l.clientProposals, l.ballot, l.preAcceptOKs, l.allEqual, l.acceptOKs, l.prepareReplies,
    l.lastTriedBallot, l.cmds, l.status, l.seq, l.deps, l.preAcceptsSent, l.preparing, l.validating,
    l.waiting, l.qSize, l.rmax, l.validateOKs, l.inv)

instance lbRec_countable : Pos.Countable (LbRec C) :=
  .ofInjective (fun x => Pos.Countable.encode x.tup) (by
    intro a b h; have h' := Pos.encode_inj h; cases a; cases b; simp_all [LbRec.tup])

def InstRec.tup (w : InstRec C) :=
  (w.cmds, w.bal, w.vbal, w.status, w.seq, w.deps, w.lb, w.initCmds, w.initSeq, w.initDeps, w.waitingK)

instance instRec_countable : Pos.Countable (InstRec C) :=
  .ofInjective (fun x => Pos.Countable.encode x.tup) (by
    intro a b h; have h' := Pos.encode_inj h; cases a; cases b; simp_all [InstRec.tup])

end countable

/-! ## `RState WCmd` as a function -/

/-- `RState`'s fields by a key `(field, a, b)`. -/
def RState.view (σ : RState WCmd) : Nat × Nat × Nat → Pos
  | (0, _, _) => Pos.Countable.encode σ.id
  | (1, _, _) => Pos.Countable.encode σ.peerOrder
  | (2, _, _) => Pos.Countable.encode σ.thrifty
  | (3, _, _) => Pos.Countable.encode σ.isLeader
  | (4, q, n) => Pos.Countable.encode (σ.inst ⟨q, n⟩)
  | (5, q, _) => Pos.Countable.encode (σ.crtInstance q)
  | (6, _, _) => Pos.Countable.encode σ.regs
  | (7, _, _) => Pos.Countable.encode σ.maxRecvBallot
  | (8, _, _) => Pos.Countable.encode σ.waitingRecoveries
  | _ => 1

theorem RState.view_inj {σ σ' : RState WCmd} (h : σ.view = σ'.view) : σ = σ' := by
  have e : ∀ k, σ.view k = σ'.view k := fun k => congrFun h k
  cases σ; cases σ'
  simp only [RState.mk.injEq]
  refine ⟨Pos.encode_inj (e (0, 0, 0)), Pos.encode_inj (e (1, 0, 0)),
    Pos.encode_inj (e (2, 0, 0)), Pos.encode_inj (e (3, 0, 0)), ?_, ?_,
    Pos.encode_inj (e (6, 0, 0)), Pos.encode_inj (e (7, 0, 0)), Pos.encode_inj (e (8, 0, 0))⟩
  · funext x; cases x with | mk q n => exact Pos.encode_inj (e (4, q, n))
  · funext q; exact Pos.encode_inj (e (5, q, 0))

end model

open model

/-- A replica's protocol state (the code's command type). -/
abbrev RS := RState WCmd

/-- A function on a countable domain as a function on `Pos`. -/
def encFun {D : Type} [Pos.Countable D] (f : D → Pos) : Pos → DiscreteO Pos :=
  fun p => ⟨@dite _ (∃ d : D, Pos.Countable.encode d = p) (Classical.propDecidable _)
    (fun h => f (Classical.choose h)) (fun _ => 1)⟩

theorem encFun_inj {D : Type} [Pos.Countable D] {f g : D → Pos} (H : encFun f = encFun g) :
    f = g := by
  funext d
  have e := congrArg DiscreteO.car (congrFun H (Pos.Countable.encode d))
  have hx : ∃ d' : D, Pos.Countable.encode d' = Pos.Countable.encode d := ⟨d, rfl⟩
  simp only [encFun] at e
  rw [dif_pos hx, dif_pos hx] at e
  have hc : Classical.choose hx = d := Pos.encode_inj (Classical.choose_spec hx)
  rwa [hc] at e

/-- A replica's state, encoded. -/
def encRS (σ : RS) : Pos → DiscreteO Pos := encFun σ.view

theorem encRS_inj {σ σ' : RS} (h : encRS σ = encRS σ') : σ = σ' :=
  RState.view_inj (encFun_inj h)

theorem map_encRS_inj : ∀ {l1 l2 : List RS}, l1.map encRS = l2.map encRS → l1 = l2
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | _ :: _, _ :: _, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [encRS_inj h.1, map_encRS_inj h.2]

theorem map_encRS_prefix {l1 l2 : List RS} (h : l1.map encRS <+: l2.map encRS) :
    l1 <+: l2 := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨a, b, rfl, ha, _⟩ := List.map_eq_append_iff.mp ht.symm
  exact ⟨b, by rw [map_encRS_inj ha]⟩

theorem prefix_getElem?' {A : Type} {l1 l2 : List A} {i : Nat} {a : A} (h : l1 <+: l2)
    (hi : l1[i]? = some a) : l2[i]? = some a := by
  obtain ⟨t, rfl⟩ := h
  grind

section ghost
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [GoGlobalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS .hasLC GF] [π : NetProtoGS]

/-! ## A fractional mono-list of replica states -/

def rsAuth (γ : GName) (q : Qp) (l : List RS) : IProp GF :=
  own γ (MonoList.auth (DFrac.own q) (l.map encRS))

def rsLb (γ : GName) (l : List RS) : IProp GF :=
  own γ (MonoList.lb (l.map encRS))

def rsIdx (γ : GName) (i : Nat) (a : RS) : IProp GF :=
  iprop(∃ l : List RS, ⌜l[i]? = some a⌝ ∗ rsLb γ l)

instance rsAuth_timeless (γ : GName) (q : Qp) (l : List RS) : Timeless (rsAuth (GF := GF) γ q l) := by
  unfold rsAuth; infer_instance
instance rsLb_timeless (γ : GName) (l : List RS) : Timeless (rsLb (GF := GF) γ l) := by
  unfold rsLb; infer_instance
instance rsLb_persistent (γ : GName) (l : List RS) : Persistent (rsLb (GF := GF) γ l) := by
  unfold rsLb; infer_instance
instance rsIdx_timeless (γ : GName) (i : Nat) (a : RS) : Timeless (rsIdx (GF := GF) γ i a) := by
  unfold rsIdx; infer_instance
instance rsIdx_persistent (γ : GName) (i : Nat) (a : RS) : Persistent (rsIdx (GF := GF) γ i a) := by
  unfold rsIdx; infer_instance

theorem rsAuth_op (γ : GName) (p q : Qp) (l : List RS) :
    rsAuth (GF := GF) γ (p + q) l ⊣⊢ rsAuth γ p l ∗ rsAuth γ q l := by
  unfold rsAuth
  rw [← (own_op γ _ _).to_eq]
  exact (congrArg (own γ) (auth_dfrac_op (.own p) (.own q) _)).to_bi

theorem rsAuth_agree (γ : GName) (q1 q2 : Qp) (l1 l2 : List RS) :
    rsAuth (GF := GF) γ q1 l1 -∗ rsAuth γ q2 l2 -∗ ⌜q1 + q2 ≤ 1 ∧ l1 = l2⌝ := by
  unfold rsAuth
  iintro H1 H2
  icombine H1 H2 gives %Hvalid
  ipureintro
  obtain ⟨hdq, hl⟩ := (auth_dfrac_op_valid ..).mp Hvalid
  exact ⟨hdq, map_encRS_inj hl⟩

theorem rsAuth_lb_valid (γ : GName) (q : Qp) (l1 l2 : List RS) :
    rsAuth (GF := GF) γ q l1 -∗ rsLb γ l2 -∗ ⌜l2 <+: l1⌝ := by
  unfold rsAuth rsLb
  iintro H1 H2
  icombine H1 H2 gives %Hvalid
  ipureintro
  obtain ⟨_, hpre⟩ := (both_dfrac_valid ..).mp Hvalid
  exact map_encRS_prefix hpre

theorem rsAuth_idx_lookup (γ : GName) (q : Qp) (l : List RS) (i : Nat) (a : RS) :
    rsAuth (GF := GF) γ q l -∗ rsIdx γ i a -∗ ⌜l[i]? = some a⌝ := by
  unfold rsIdx
  iintro H1 H2
  icases H2 with ⟨%l1, %Hl1, H2⟩
  icases rsAuth_lb_valid γ q l l1 $$ H1 H2 with %Hpre
  ipureintro
  exact prefix_getElem?' Hpre Hl1

theorem rsLb_get (γ : GName) (q : Qp) (l : List RS) : rsAuth (GF := GF) γ q l ⊢ rsLb γ l := by
  unfold rsAuth rsLb
  exact own_mono γ _ _ (included ..)

theorem rsIdx_get (γ : GName) (q : Qp) (l : List RS) (i : Nat) (a : RS)
    (h : l[i]? = some a) : rsAuth (GF := GF) γ q l ⊢ rsAuth γ q l ∗ rsIdx γ i a := by
  iintro H
  ihave #Hlb := rsLb_get γ q l $$ H
  iframe H
  unfold rsIdx
  iexists l
  iframe Hlb %h

theorem rsAuth_alloc (l : List RS) : ⊢ |==> ∃ γ, rsAuth (GF := GF) γ 1 l := by
  unfold rsAuth
  imod own_alloc (●ML (l.map encRS) • ◯ML (l.map encRS))
    ((both_valid ..).mpr List.prefix_rfl) with ⟨%γ, H⟩
  imodintro
  iexists γ
  icases (own_op γ _ _).1 $$ H with ⟨$, -⟩

theorem rsAuth_update_app (γ : GName) (l : List RS) (l' : List RS) :
    rsAuth (GF := GF) γ 1 l ==∗ rsAuth γ 1 (l ++ l') := by
  unfold rsAuth
  iintro H
  iapply own_update γ _ _ (update _ ((List.prefix_append l l').map _)) $$ H

/-! ## Finitely many names by index -/

theorem allocFun {B : Type} (b0 : B) (R : Nat → B → IProp GF)
    (h : ∀ i, ⊢ |==> ∃ b, R i b) : ∀ (l : List Nat), l.Nodup →
    ⊢ |==> ∃ g : Nat → B, [∗list] i ∈ l, R i (g i)
  | [], _ => by
    iapply bupd_intro
    iexists (fun _ => b0)
    iapply BigSepL.bigSepL_nil.2
    iempintro
  | a :: l, hl => by
    have ha : a ∉ l := (List.nodup_cons.mp hl).1
    imod allocFun b0 R h l (List.nodup_cons.mp hl).2 with ⟨%g, H⟩
    imod h a with ⟨%b, Hb⟩
    imodintro
    iexists (fun j => if j = a then b else g j)
    iapply BigSepL.bigSepL_cons.2
    isplitl [Hb]
    · simp only [ite_true]; iexact Hb
    · iapply BigSepL.bigSepL_mono ?_ $$ H
      intro _ j hj
      have hj' : j ≠ a := fun e => ha (e ▸ List.mem_of_getElem? hj)
      simp only [if_neg hj']
      exact .rfl

end ghost

end Perennial.github_com.imdea_software.swiftpaxos_epaxos
