/-
**The server's link of the apply protocol's state to its KV mirror** (B2, `notes/etcd-dist-d6.md` §13.5,
§13.10.4, as built in §13.12). The apply protocol's invariant `consInv γ Rw Lk` keeps a caller's link
`Lk : TLink GF` (`InvApply.lean`): a boot part `Lk.B`, which `bootstrap` takes from its caller, and a live
part `Lk.IL s` at the protocol's state `s`, from the boot's end on (`consLk`). This module is the server's
instance, `srvLink γ γw`:

- the boot part is half of the server's late slot `γw` at `none` (the server keeps the other half);
- the live part is the slot published at the names `nm : SrvLate` the server makes after `bootstrap` (the KV
  mirror's, the KV model's, the raft log's start), with `ixLinkAt γ nm s`: an eighth of the mirror `nm.γs.st`
  at the KV model of a committed prefix `A`, which reaches into `[s.eff, s.p]`, or, while the entry's writes
  are pending, one past `s.p` (13.5's `ixLink`).

Untrusted and server-internal: none of these names is in an axiom's text (the four `bootstrap.wp_proof*` are
stated over any `Lk`). Here: the definitions, the late slot's countable names (13.10.5's obligation 3), and the
link's moves at the protocol's steps: any change of the consistent index alone (`lkMoveK_srvLink`, what
`wp_ci_get` takes: 13.10.7's open item), the post-lock hook (`lkStep_srvLink_hook`), a skipped entry
leaving an identity row (`lkStep_srvLink_skipId`, d6 a5's gap (i): the rows `idRows` of `(eff, p]` make every
committed prefix ending in `[eff, p]` have one KV model, `idRows_agree`, `ixLinkAt_model`), the deferred index
advance (`lkStep_srvLink_advance`), and the entry's close after its bump (`lkStep_srvLink_doneBumped`) or, for an
entry whose KV step is the identity, with the prefix extended (`lkStep_srvLink_closeId`, over
`lkStep_srvLink_relink`: 13.5's Q3). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApply
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRequest
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVStoreCore

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

/-! ## The late slot's names, countable -/

section count

/-- `lease.Mode` as a number. -/
def leaseModeEnc : lease.Mode → Nat
  | .none => 0
  | .mono => 1
  | .revocable => 2

def leaseModeDec : Nat → lease.Mode
  | 0 => .none
  | 1 => .mono
  | _ => .revocable

instance leaseMode_countable : Pos.Countable lease.Mode :=
  countableOfLeftInverse leaseModeEnc leaseModeDec (fun m => by cases m <;> rfl)

/-- An applier chain as its layers' tags, outermost first. -/
def chainEnc : apply.Chain → List (Nat × Bool)
  | .backend => []
  | .auth on c => (0, on) :: chainEnc c
  | .quota c => (1, false) :: chainEnc c
  | .capped c => (2, false) :: chainEnc c
  | .corrupt c => (3, false) :: chainEnc c

def chainDec : List (Nat × Bool) → apply.Chain
  | [] => .backend
  | (0, on) :: l => .auth on (chainDec l)
  | (1, _) :: l => .quota (chainDec l)
  | (2, _) :: l => .capped (chainDec l)
  | (_, _) :: l => .corrupt (chainDec l)

theorem chainDec_enc (c : apply.Chain) : chainDec (chainEnc c) = c := by
  induction c with
  | backend => rfl
  | auth on c ih => simp only [chainEnc, chainDec, ih]
  | quota c ih => simp only [chainEnc, chainDec, ih]
  | capped c ih => simp only [chainEnc, chainDec, ih]
  | corrupt c ih => simp only [chainEnc, chainDec, ih]

instance chain_countable : Pos.Countable apply.Chain :=
  countableOfLeftInverse chainEnc chainDec chainDec_enc

instance idNames_countable : Pos.Countable IdNames :=
  countableOfLeftInverse
    (fun x => (x.issued, x.cnt, x.slot, x.pfx, x.wn, x.inc, x.fs, x.pend, x.gen))
    (fun t => ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.1,
      t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2⟩)
    (fun x => by cases x; rfl)

/-- (#90, the promise ghost's S3) The lease timing's names and constants (`KVNames.lt`). -/
instance leaseTimeNames_countable : Pos.Countable LeaseTimeNames :=
  countableOfLeftInverse (fun x => (x.pr, x.rg, x.eo, x.gs, x.go, x.sp, x.D, x.mt))
    (fun t => ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2⟩)
    (fun x => by cases x; rfl)

instance kvNames_countable : Pos.Countable KVNames :=
  countableOfLeftInverse
    (fun x => (x.st, x.c0, x.ch0, x.log0, x.cok, x.hi, x.ids, x.hist, x.rlog, x.cret, x.lm, x.gps, x.wlg,
      x.au, x.lp, x.rt, x.clk, x.dep, x.lt))
    (fun t => ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.1,
      t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.1,
      t.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩)
    (fun x => by cases x; rfl)

instance kvsNames_countable : Pos.Countable srvApi.KVSNames :=
  countableOfLeftInverse (fun x => (x.st, x.cr, x.slog, x.nlog))
    (fun t => ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩) (fun x => by cases x; rfl)

/-- (d6 §13.10.4) **The names the server's link and row need that do not exist at `bootstrap`**: the KV
mirror's names, the KV model's names and the raft log's start (`ReadNames`' `kv` and `raft.pre`/`raft.ai0`;
`raft.raft` is `bootstrap`'s own). First-order, so the late slot agrees on them without a later. -/
structure SrvLate where
  γs : srvApi.KVSNames
  γk : KVNames
  pre : List EntryModel
  ai0 : w64
  /-- (d6 §13.12.5) the monotone counter of the protocol's applied index `s.p`: `ixLinkAt` holds its authority,
  the entry's target witness `srvNxT` a lower bound -/
  γp : GName
  /-- (d6 round 2, the Finding 4 closure (a)) the bump witness's name: `ixLinkAt` holds `token γb` while the linked
  prefix ends at most at `s.p` (not bumped); the KV bump hands it out (`ixLinkAt_bump`), the entry's close after the
  bump takes it back (`lkStep_srvLink_doneBumped`), so that close is ordered after the bump -/
  γb : GName
  /-- (d6 round (B) B2, Finding 8b) the lend flag: half beside `ixLinkAt` in the live part (at `false`) or in its lent arm
  (at `true`, `lentAt`), half with the apply thread (`lendHalf`, in `srvBeOwn` between entries); the snapshot's swap flips it
  to `true` (`srvLink_lend`), the restore back (`srvLink_relink_restore`), so the post-lock hook's step, with the thread's half
  at `false`, refutes the lent arm (`lkStepR_srvLink_hook`) -/
  γlend : GName
  /-- (d6 round (B) B2, Finding 9, coordinator-E #84 7525801468) the unbumped witness's name: the apply thread holds
  `token γu` while the linked prefix ends at most at `s.p`; the bump takes it into the link (and hands out `γb`), the
  entry's close after the bump gives it back (`lkStep_srvLink_doneBumped`), and a close with no bump takes it to refute
  the bumped arm (`lkStep_srvLink_closeId`) -/
  γu : GName

instance srvLate_countable : Pos.Countable SrvLate :=
  countableOfLeftInverse (fun x => (x.γs, x.γk, x.pre, x.ai0, x.γp, x.γb, x.γlend, x.γu))
    (fun t => ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2⟩)
    (fun x => by cases x; rfl)

end count

/-! ## The link -/

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **The late slot published** (persistent): at the names `nm`, for good. -/
def latePub (γw : GName) (nm : SrvLate) : IProp GF := dghostVar γw DFrac.discard (some nm)

instance latePub_persistent (γw : GName) (nm : SrvLate) : Persistent (latePub (GF := GF) γw nm) := by
  unfold latePub; infer_instance

instance latePub_timeless (γw : GName) (nm : SrvLate) : Timeless (latePub (GF := GF) γw nm) := by
  unfold latePub; infer_instance

/-- (d6 round (B) B2, coordinator-E (F)) **The server's late slot, fresh**: the whole slot `ρ.lw` at `none`, allocated with
the member's names (`srvMemberBoot_allocK`, a restart's `restartReqNames`), one of the names `NewServer` takes fresh: it
splits it, half to `bootstrap` as its link's boot part (`srvLink`'s `B`), half kept until it publishes the late names. -/
def srvLateFresh (ρ : ReqNames) : IProp GF := dghostVar ρ.lw (DFrac.own 1) (none : Option SrvLate)

instance srvLateFresh_timeless (ρ : ReqNames) : Timeless (srvLateFresh (GF := GF) ρ) := by
  unfold srvLateFresh; infer_instance

/-- (d6 round (B) B2, layer C, coordinator-E #84 7525801468) **The server's late slot published at its names**
(persistent): the names of the KV mirror, the KV model and the raft log's start are the environment's and the read
names'. In `isServer` beside the protocol at the server's link. -/
def srvLatePub (γw : GName) (γr : ReadNames) (E : apply.AEnv GF) : IProp GF :=
  iprop(∃ nm : SrvLate, latePub γw nm ∗
    ⌜nm.γs = E.γs ∧ nm.γk = γr.kv ∧ nm.pre = γr.raft.pre ∧ nm.ai0 = γr.raft.ai0⌝)

instance srvLatePub_persistent (γw : GName) (γr : ReadNames) (E : apply.AEnv GF) :
    Persistent (srvLatePub (GF := GF) γw γr E) := by
  unfold srvLatePub; infer_instance

/-- The raft log's names at the late slot's (the committed prefixes' `srvRLogLb`). -/
abbrev lateRN (γ : SrvRaft) (nm : SrvLate) : ServerRaftNames := ⟨γ, nm.pre, nm.ai0⟩

/-- (d6 a5, gap (i)) **An identity row** (persistent): the committed entry at the index `j` is a KV identity, every
committed prefix ending at `j` has the KV model of the prefix one shorter. What a skipped entry leaves behind
(`lkStep_srvLink_skipId`'s `R` gives it). -/
def idRow (γ : SrvRaft) (nm : SrvLate) (j : Int) : IProp GF :=
  iprop(□ ∀ A : List EntryModel, srvRLogLb (lateRN γ nm) A -∗ ⌜uint.Z nm.ai0 + A.length = j⌝ -∗
    ⌜kvModel nm.γk A = kvModel nm.γk A.dropLast⌝)

instance idRow_persistent (γ : SrvRaft) (nm : SrvLate) (j : Int) : Persistent (idRow (GF := GF) γ nm j) := by
  unfold idRow; infer_instance

instance idRow_timeless (γ : SrvRaft) (nm : SrvLate) (j : Int) : Timeless (idRow (GF := GF) γ nm j) := by
  unfold idRow; infer_instance

/-- (d6 a5, gap (i)) **The identity rows of `(eff, p]`** (persistent): every entry the protocol moved `p` past
without moving `eff` (a skipped entry) is a KV identity, so every committed prefix ending in `[eff, p]` has the
same KV model (`idRows_agree`). -/
def idRows (γ : SrvRaft) (nm : SrvLate) (eff p : Int) : IProp GF :=
  iprop(□ ∀ j : Int, ⌜eff < j ∧ j ≤ p⌝ -∗ idRow γ nm j)

instance idRows_persistent (γ : SrvRaft) (nm : SrvLate) (eff p : Int) :
    Persistent (idRows (GF := GF) γ nm eff p) := by
  unfold idRows; infer_instance

instance idRows_timeless (γ : SrvRaft) (nm : SrvLate) (eff p : Int) :
    Timeless (idRows (GF := GF) γ nm eff p) := by
  unfold idRows; infer_instance

/-- The rows of a range hold for any subrange. -/
theorem idRows_sub (γ : SrvRaft) (nm : SrvLate) (eff p eff' p' : Int)
    (h : ∀ j : Int, eff' < j ∧ j ≤ p' → eff < j ∧ j ≤ p) :
    idRows (GF := GF) γ nm eff p ⊢ idRows γ nm eff' p' := by
  unfold idRows
  iintro #H
  imodintro
  iintro %j %hj
  iapply H
  ipureintro; exact h j hj

/-- The rows of a range, and one more at its end. -/
theorem idRows_snoc (γ : SrvRaft) (nm : SrvLate) (eff p i : Int) (hi : i = p + 1) :
    idRows (GF := GF) γ nm eff p ∗ idRow γ nm i ⊢ idRows γ nm eff i := by
  unfold idRows
  iintro ⟨#H, #Hi⟩
  imodintro
  iintro %j %hj
  by_cases hj' : j ≤ p
  · iapply H
    ipureintro; omega
  · have : j = i := by omega
    subst this
    iexact Hi

/-- The rows of `(eff, p]` and a committed prefix `B` ending at most at `p`: its prefixes from the length `n` on,
whose end is at least `eff`, have one KV model. -/
theorem idRows_take (γ : SrvRaft) (nm : SrvLate) (eff p : Int) (B : List EntryModel) (n : Nat)
    (hn : eff ≤ uint.Z nm.ai0 + n) (hB : uint.Z nm.ai0 + B.length ≤ p) :
    ∀ d : Nat, n + d ≤ B.length →
      idRows (GF := GF) γ nm eff p ∗ srvRLogLb (lateRN γ nm) B ⊢
        ⌜kvModel nm.γk (B.take (n + d)) = kvModel nm.γk (B.take n)⌝
  | 0, _ => by iintro -; ipureintro; rfl
  | d + 1, hd => by
    iintro ⟨#H, #HB⟩
    ihave %IH := idRows_take γ nm eff p B n hn hB d (by omega) $$ [H HB]
    · iframe H HB
    ihave #Hlb := srvRLogLb_mono (lateRN γ nm) (B.take (n + (d + 1))) B (List.take_prefix _ _) $$ HB
    iunfold idRows at H
    ihave #Hr := H $$ %(uint.Z nm.ai0 + (n + (d + 1) : Nat)) []
    · ipureintro; omega
    iunfold idRow at Hr
    ihave %Hid := Hr $$ Hlb []
    · ipureintro; rw [List.length_take]; omega
    ipureintro
    rw [Hid, List.dropLast_take, ← IH]
    all_goals first | rfl | omega | congr 2

/-- (d6 a5, gap (i)) **The rows make the KV model constant on `[eff, p]`**: two committed prefixes ending in
`[eff, p]` have the same KV model. -/
theorem idRows_agree (γ : SrvRaft) (nm : SrvLate) (eff p : Int) (A B : List EntryModel)
    (hA : eff ≤ uint.Z nm.ai0 + A.length ∧ uint.Z nm.ai0 + A.length ≤ p)
    (hB : eff ≤ uint.Z nm.ai0 + B.length ∧ uint.Z nm.ai0 + B.length ≤ p) :
    idRows (GF := GF) γ nm eff p ∗ srvRLogLb (lateRN γ nm) A ∗ srvRLogLb (lateRN γ nm) B ⊢
      ⌜kvModel nm.γk A = kvModel nm.γk B⌝ := by
  iintro ⟨#H, #HA, #HB⟩
  ihave %Hc := srvRLogLb_prefix (lateRN γ nm) A B $$ [HA HB]
  · iframe HA HB
  rcases Hc with Hc | Hc
  · ihave %E := idRows_take γ nm eff p B A.length hA.1 hB.2 (B.length - A.length) (by have := Hc.length_le; omega)
      $$ [H HB]
    · iframe H HB
    ipureintro
    have h1 : A.length + (B.length - A.length) = B.length := by have := Hc.length_le; omega
    rw [h1, List.take_length, ← List.prefix_iff_eq_take.1 Hc] at E
    exact E.symm
  · ihave %E := idRows_take γ nm eff p A B.length hB.1 hA.2 (A.length - B.length) (by have := Hc.length_le; omega)
      $$ [H HA]
    · iframe H HA
    ipureintro
    have h1 : B.length + (A.length - B.length) = A.length := by have := Hc.length_le; omega
    rw [h1, List.take_length, ← List.prefix_iff_eq_take.1 Hc] at E
    exact E

/-- The link's pure part: the committed prefix's end `e = ai0 + |A|` reaches into `[eff, p]`, or one past `p`
while the entry's writes are pending (between the bump and the entry's close). -/
def ixLinkOk (s : ApplyState) (e : Int) : Prop :=
  (uint.Z s.eff ≤ e ∧ e ≤ uint.Z s.p) ∨ (s.pending = true ∧ e = uint.Z s.p + 1)

/-- (B2, d6 §13.5's `ixLink` at the published names) **The store's mirror linked to the protocol's state**:
an eighth of the mirror `nm.γs.st` at the KV model of a committed prefix `A` (with some pending changes),
whose end is linked to `s` (`ixLinkOk`). (d6 §13.12.5) With the authority of the counter of `s.p` (`nm.γp`): `p` only
moves forward, so a lower bound of it (`srvNxT`'s) is persistent. (d6 a5, gap (i)) With the identity rows of
`(s.eff, s.p]` (`idRows`): every committed prefix ending in `[s.eff, s.p]` has one KV model (`ixLinkAt_model`).
(d6 round 2, the Finding 4 closure (a)) With the bump witness `token nm.γb` while the prefix ends at most at `s.p`:
the bump, which moves the prefix past `s.p`, hands it out. -/
def ixLinkAt (γ : SrvRaft) (nm : SrvLate) (s : ApplyState) : IProp GF :=
  iprop(∃ (pd : Option (List mvcc.Change)) (A : List EntryModel),
    ghostVar nm.γs.st (1 : Qp).half.half.half (kvModel nm.γk A, pd) ∗
    srvRLogLb (⟨γ, nm.pre, nm.ai0⟩ : ServerRaftNames) A ∗
    monoNatAuthOwn nm.γp 1 (uint.nat s.p) ∗
    ⌜ixLinkOk s (uint.Z nm.ai0 + A.length)⌝ ∗ idRows γ nm (uint.Z s.eff) (uint.Z s.p) ∗
    ((⌜uint.Z s.p < uint.Z nm.ai0 + A.length⌝ ∗ token nm.γu) ∨
      (⌜uint.Z nm.ai0 + A.length ≤ uint.Z s.p⌝ ∗ token nm.γb)))

instance ixLinkAt_timeless (γ : SrvRaft) (nm : SrvLate) (s : ApplyState) :
    Timeless (ixLinkAt (GF := GF) γ nm s) := by
  unfold ixLinkAt; infer_instance

/-- (d6 round (B) B2, gap (ii) in Go's order) **The link's lent arm**: between the snapshot's swap (`ci.SetBackend`,
`srvLink_lend`) and its `KV.Restore` (`srvLink_relink_restore`) the link's contents are with the apply thread; the lend flag's
half at `true`, and nothing in flight. -/
def lentAt (nm : SrvLate) (s : ApplyState) : IProp GF :=
  iprop(⌜s.pending = false⌝ ∗ ghostVar nm.γlend (1 : Qp).half true)

instance lentAt_timeless (nm : SrvLate) (s : ApplyState) : Timeless (lentAt (GF := GF) nm s) := by
  unfold lentAt; infer_instance

/-- (d6 round (B) B2, Finding 8b) **The apply thread's half of the lend flag** (in `srvBeOwn` at `false` between entries). -/
def lendHalf (γw : GName) (b : Bool) : IProp GF :=
  iprop(∃ nm : SrvLate, latePub γw nm ∗ ghostVar nm.γlend (1 : Qp).half b)

instance lendHalf_timeless (γw : GName) (b : Bool) : Timeless (lendHalf (GF := GF) γw b) := by
  unfold lendHalf; infer_instance

/-- (B2, d6 §13.10.4 with the boot part of §13.10.7) **The server's link**: the boot part is half of the late
slot `γw` at `none`, the live part the slot published at some names with the mirror linked at them (and the lend flag's
half at `false`), or (d6 round (B) B2) lent (`lentAt`). -/
def srvLink (γ : SrvRaft) (γw : GName) : TLink GF :=
  ⟨dghostVar γw (DFrac.own (1 : Qp).half) (none : Option SrvLate),
   fun s => iprop(∃ nm : SrvLate, latePub γw nm ∗
     ((ixLinkAt γ nm s ∗ ghostVar nm.γlend (1 : Qp).half false) ∨ lentAt nm s)),
   by infer_instance,
   fun _ => by infer_instance⟩

theorem srvLink_IL (γ : SrvRaft) (γw : GName) (s : ApplyState) :
    (srvLink (GF := GF) γ γw).IL s = iprop(∃ nm : SrvLate, latePub γw nm ∗
      ((ixLinkAt γ nm s ∗ ghostVar nm.γlend (1 : Qp).half false) ∨ lentAt nm s)) := rfl

/-- The lent arm stays along a step that keeps nothing in flight. -/
theorem lentAt_mono (nm : SrvLate) (s s' : ApplyState) (hpd : s.pending = false → s'.pending = false) :
    lentAt (GF := GF) nm s ⊢ lentAt nm s' := by
  unfold lentAt
  iintro ⟨%h, H⟩
  iframe H
  ipureintro; exact hpd h

/-! ### The link's moves -/

/-- The live part moves along any step that keeps the applied index and the link's pure part, and whose range
`(eff, p]` is inside the old one (the identity rows). -/
theorem srvLink_IL_mono (γ : SrvRaft) (γw : GName) (s s' : ApplyState) (hp : s'.p = s.p)
    (h : ∀ e : Int, ixLinkOk s e → ixLinkOk s' e)
    (hr : ∀ j : Int, uint.Z s'.eff < j ∧ j ≤ uint.Z s'.p → uint.Z s.eff < j ∧ j ≤ uint.Z s.p)
    (hpd : s.pending = false → s'.pending = false) :
    (srvLink (GF := GF) γ γw).IL s ⊢ (srvLink γ γw).IL s' := by
  rw [srvLink_IL, srvLink_IL]
  iintro ⟨%nm, #Hp, HL⟩
  iexists nm
  iframe Hp
  icases HL with (⟨HL, Hf⟩ | HL)
  rotate_left
  · iright; iapply lentAt_mono nm s s' hpd $$ HL
  ileft
  iframe Hf
  unfold ixLinkAt
  icases HL with ⟨%pd, %A, Hm, #Hlb, Hc, %Hok, #Hr, Hb⟩
  iexists pd, A
  rw [hp]
  iframe Hm Hlb Hc
  isplitr
  · ipureintro
    exact h _ Hok
  isplitr [Hb]
  · iapply (idRows_sub γ nm _ _ _ _ (fun j hj => hr j (by rw [hp]; exact hj)))
    iexact Hr
  iexact Hb

/-- (d6 §13.12.5) The live part moves along any step that does not decrease the applied index, keeps the link's
pure part and whose range `(eff, p]` is inside the old one: the counter of `s.p` moves with it. A prefix past the old
`p` stays past the new one (`hb`: the bump witness is not needed). -/
theorem ixLinkAt_step (γ : SrvRaft) (nm : SrvLate) (s s' : ApplyState) (hp : uint.nat s.p ≤ uint.nat s'.p)
    (h : ∀ e : Int, ixLinkOk s e → ixLinkOk s' e)
    (hr : ∀ j : Int, uint.Z s'.eff < j ∧ j ≤ uint.Z s'.p → uint.Z s.eff < j ∧ j ≤ uint.Z s.p)
    (hb : ∀ e : Int, ixLinkOk s e → uint.Z s.p < e → uint.Z s'.p < e) :
    ixLinkAt (GF := GF) γ nm s ⊢ |==> ixLinkAt γ nm s' := by
  unfold ixLinkAt
  iintro ⟨%pd, %A, Hm, #Hlb, Hc, %Hok, #Hr, Hb⟩
  imod mono_nat_own_update (uint.nat s'.p) hp $$ Hc with ⟨Hc, -⟩
  imodintro
  iexists pd, A
  iframe Hm Hlb Hc
  isplitr
  · ipureintro
    exact h _ Hok
  isplitr [Hb]
  · iapply (idRows_sub γ nm _ _ _ _ hr)
    iexact Hr
  icases Hb with (⟨%Hb, Hb⟩ | ⟨%Hb, Hb⟩)
  · ileft; iframe Hb; ipureintro; exact hb _ Hok Hb
  · iright; iframe Hb; ipureintro
    have : uint.Z s.p ≤ uint.Z s'.p := by word
    omega

theorem srvLink_IL_step (γ : SrvRaft) (γw : GName) (s s' : ApplyState) (hp : uint.nat s.p ≤ uint.nat s'.p)
    (h : ∀ e : Int, ixLinkOk s e → ixLinkOk s' e)
    (hr : ∀ j : Int, uint.Z s'.eff < j ∧ j ≤ uint.Z s'.p → uint.Z s.eff < j ∧ j ≤ uint.Z s.p)
    (hb : ∀ e : Int, ixLinkOk s e → uint.Z s.p < e → uint.Z s'.p < e)
    (hpd : s.pending = false → s'.pending = false) :
    (srvLink (GF := GF) γ γw).IL s ⊢ |==> (srvLink γ γw).IL s' := by
  rw [srvLink_IL, srvLink_IL]
  iintro ⟨%nm, #Hp, HL⟩
  icases HL with (⟨HL, Hf⟩ | HL)
  rotate_left
  · imodintro; iexists nm; iframe Hp; iright; iapply lentAt_mono nm s s' hpd $$ HL
  imod ixLinkAt_step γ nm s s' hp h hr hb $$ HL with HL
  imodintro
  iexists nm
  iframe Hp
  ileft
  iframe HL Hf

/-- A step that does not decrease the applied index, keeps the link's pure part and stays inside the range
`(eff, p]`, and keeps a prefix past `p` past it, keeps the link. -/
theorem lkStep_srvLink (γ0 : ApplyNames) (γ : SrvRaft) (γw : GName) (R : IProp GF) (s s' : ApplyState)
    (hp : uint.nat s.p ≤ uint.nat s'.p) (h : ∀ e : Int, ixLinkOk s e → ixLinkOk s' e)
    (hr : ∀ j : Int, uint.Z s'.eff < j ∧ j ≤ uint.Z s'.p → uint.Z s.eff < j ∧ j ≤ uint.Z s.p)
    (hb : ∀ e : Int, ixLinkOk s e → uint.Z s.p < e → uint.Z s'.p < e)
    (hpd : s.pending = false → s'.pending = false) :
    lkStep γ0 (srvLink (GF := GF) γ γw) R s s' :=
  lkStep_of_IL γ0 _ R s s' (by
    iintro ⟨-, HI⟩
    iapply srvLink_IL_step γ γw s s' hp h hr hb hpd
    iexact HI)

/-- (d6 §13.10.7's open item) **The server's link moves with the consistent index alone**: its live part does
not read `k`. What `wp_ci_get` and the slow path's store (`ci_load_store_au`) take at runtime. -/
theorem lkMoveK_srvLink (γ0 : ApplyNames) (γ : SrvRaft) (γw : GName) :
    lkMoveK γ0 (srvLink (GF := GF) γ γw) iprop(True) :=
  lkMoveK_of_IL γ0 _ (fun s _ => srvLink_IL_mono γ γw s _ rfl (fun _ h => h) (fun _ h => h) (fun h => h))

/-- **The post-lock hook keeps the link** (`hook_set_au`: `k := i`, the writes pending): with nothing in
flight the prefix's end is in `[eff, p]`, and the hook moves neither. (d6 round (B) B2, Finding 8b) The apply thread's half
of the lend flag at `false` refutes the lent arm, and is given back. -/
theorem lkStepR_srvLink_hook (γ0 : ApplyNames) (γ : SrvRaft) (γw : GName) (s : ApplyState) (i : w64) :
    lendHalf (GF := GF) γw false ∗ consLk γ0 (srvLink γ γw) s ⊢
      |==> (lendHalf γw false ∗ consLk γ0 (srvLink γ γw) { s with k := i, pending := true }) := by
  iintro ⟨Hh, HL⟩
  iunfold consLk at HL
  iunfold consLk
  icases HL with (HB | ⟨He, HI⟩)
  · iframe Hh; imodintro; ileft; iexact HB
  rw [srvLink_IL, srvLink_IL]
  iunfold lendHalf at Hh
  icases Hh with ⟨%nm', #Hp', Hh⟩
  icases HI with ⟨%nm, #Hp, HL⟩
  iunfold latePub at Hp Hp'
  icombine Hp Hp' gives %Hn
  obtain ⟨-, Hn⟩ := Hn
  have Hn' := Option.some_inj.mp Hn
  subst nm'
  icases HL with (⟨HL, Hf⟩ | HL)
  rotate_left
  · iunfold lentAt at HL
    icases HL with ⟨-, Ht⟩
    iexfalso
    icombine Hh Ht gives %Hc
    obtain ⟨-, Hc⟩ := Hc
    exact absurd Hc (by decide)
  imod (ixLinkAt_step γ nm s { s with k := i, pending := true } (Nat.le_refl _) (fun e h => by
    unfold ixLinkOk at h ⊢
    rcases h with h | ⟨_, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨rfl, h⟩) (fun _ h => h) (fun _ _ h => h)) $$ HL with HL
  imodintro
  isplitl [Hh]
  · iunfold lendHalf; iexists nm; iunfold latePub; iframe Hp Hh
  iright
  iframe He
  try rw [srvLink_IL]
  iexists nm
  iunfold latePub
  iframe Hp
  ileft
  iframe HL Hf

/-- **The deferred advance keeps the link** (`ci_advance_au`: `k := i` alone). -/
theorem lkStep_srvLink_advance (γ0 : ApplyNames) (γ : SrvRaft) (γw : GName) (s : ApplyState) (i : w64) :
    lkStep γ0 (srvLink (GF := GF) γ γw) iprop(True) s { s with k := i } :=
  lkStep_srvLink γ0 γ γw _ s _ (Nat.le_refl _) (fun _ h => h) (fun _ h => h) (fun _ _ h => h) (fun h => h)

/-- The boot part of the server's link. -/
theorem srvLink_B (γ : SrvRaft) (γw : GName) :
    (srvLink (GF := GF) γ γw).B = dghostVar γw (DFrac.own (1 : Qp).half) (none : Option SrvLate) := rfl

/-- **The published slot refutes the link's boot part.** -/
theorem srvLink_B_pub (γ : SrvRaft) (γw : GName) (nm : SrvLate) :
    latePub (GF := GF) γw nm ∗ (srvLink γ γw).B ⊢ iprop(False) := by
  rw [srvLink_B]
  unfold latePub
  iintro ⟨Hp, HB⟩
  icombine Hp HB gives %Hc
  obtain ⟨-, h⟩ := Hc
  exact absurd h (by simp)

/-- (d6 round 2, the Finding 4 closure (a)) **The bump witness**: the published link's token, which the link holds while
its prefix ends at most at `p` and the KV bump hands out (`ixLinkAt_bump`). What the entry's close after the bump takes
(`lkStep_srvLink_doneBumped`): whoever holds it, the link is past `p`. -/
def bumpWit (γw : GName) : IProp GF := iprop(∃ nm : SrvLate, latePub γw nm ∗ token nm.γb)

instance bumpWit_timeless (γw : GName) : Timeless (bumpWit (GF := GF) γw) := by
  unfold bumpWit; infer_instance

/-- (d6 round (B) B2, Finding 9, coordinator-E #84 7525801468) **The unbumped witness**: the published link's second
token, which the apply thread holds while the link ends at most at `s.p` and the bump takes into the link. A close with
no bump refutes the bumped arm with it (`lkStep_srvLink_closeId`). -/
def unbumpWit (γw : GName) : IProp GF := iprop(∃ nm : SrvLate, latePub γw nm ∗ token nm.γu)

instance unbumpWit_timeless (γw : GName) : Timeless (unbumpWit (GF := GF) γw) := by
  unfold unbumpWit; infer_instance

/-- **The entry's close after its bump keeps the link** (`writes_doneR`: `eff = p = k`, the writes no longer
pending, where the hook set `k = p + 1`): with the bump witness (`bumpWit`, which the bump handed out: the round-2
Finding 4 closure, (a)), the link does not hold the token, so its prefix ends past `p`, in its pending disjunct, at
`p + 1 = k`; the token goes back to the link at the new state. The range `(k, k]` is empty: no identity row is
needed. (Until round 2 the caller stated "the link is in its pending disjunct" as a pure premise, which nothing
could give it: Finding 4.) -/
theorem lkStep_srvLink_doneBumped (γ0 : ApplyNames) (γ : SrvRaft) (γw : GName) (s : ApplyState)
    (hk : uint.Z s.k = uint.Z s.p + 1) (hpd : s.pending = true) :
    bumpWit (GF := GF) γw ∗ consLk γ0 (srvLink γ γw) s ⊢
      |==> (unbumpWit γw ∗ consLk γ0 (srvLink γ γw) { k := s.k, p := s.k, eff := s.k, pending := false }) := by
  iintro ⟨Ht, HL⟩
  iunfold consLk at HL
  iunfold consLk
  iunfold bumpWit at Ht
  icases Ht with ⟨%nm', #Hp', Ht⟩
  icases HL with (HB | ⟨He, HI⟩)
  · iexfalso; iapply srvLink_B_pub γ γw nm' $$ [$Hp' $HB]
  rw [srvLink_IL, srvLink_IL]
  icases HI with ⟨%nm, #Hp, HL⟩
  iunfold latePub at Hp Hp'
  icombine Hp Hp' gives %Hn
  obtain ⟨-, Hn⟩ := Hn
  have Hn' := Option.some_inj.mp Hn
  subst nm'
  icases HL with (⟨HL, Hf⟩ | HL)
  rotate_left
  · iunfold lentAt at HL
    icases HL with ⟨%Hc, -⟩
    rw [hpd] at Hc; exact absurd Hc (by decide)
  iunfold ixLinkAt at HL
  icases HL with ⟨%pd, %A, Hm, #Hlb, Hc, %Hok, #Hr, Hb⟩
  icases Hb with (⟨%Hb, Hu⟩ | ⟨-, Hb⟩)
  rotate_left
  · iexfalso
    iapply (token_exclusive (GF := GF) nm.γb) $$ Ht Hb
  have he : uint.Z nm.ai0 + A.length = uint.Z s.p + 1 := by
    unfold ixLinkOk at Hok; omega
  imod mono_nat_own_update (uint.nat s.k) (by word) $$ Hc with ⟨Hc, -⟩
  imodintro
  isplitl [Hu]
  · iunfold unbumpWit; iexists nm; iunfold latePub; iframe Hp Hu
  iright
  iframe He
  iexists nm
  iunfold latePub
  iframe Hp
  ileft
  iframe Hf
  iunfold ixLinkAt
  iexists pd, A
  iframe Hm Hlb Hc
  isplitr
  · ipureintro
    unfold ixLinkOk
    left; dsimp only; omega
  isplitr [Ht]
  · unfold idRows
    imodintro
    iintro %j %hj
    exfalso; dsimp only at hj; omega
  iright
  iframe Ht
  ipureintro; dsimp only; omega

/-- **A step that re-links the mirror to another committed prefix with the same KV model** (13.5's Q3: the
close of an entry whose KV step is the identity, where no bump moved the prefix): with the resource `R`, every
committed prefix `A` linked at `s`, with the identity rows of `s`, gives a committed prefix `A'` of the same KV
model linked at `s'`, with the rows of `s'`. The mirror's eighth is kept as it is, and so is the bump witness: the
link is not in its pending disjunct (`hnb`), so it holds the witness. -/
theorem lkStep_srvLink_relink (γ0 : ApplyNames) (γ : SrvRaft) (γw : GName) (R : IProp GF)
    (s s' : ApplyState) (hp : uint.nat s.p ≤ uint.nat s'.p)
    (hpd : s'.pending = false)
    (h : ∀ (nm : SrvLate) (A : List EntryModel),
      R ∗ latePub γw nm ∗ srvRLogLb (lateRN γ nm) A ∗ idRows γ nm (uint.Z s.eff) (uint.Z s.p) ∗
        ⌜ixLinkOk s (uint.Z nm.ai0 + A.length) ∧ uint.Z nm.ai0 + A.length ≤ uint.Z s.p⌝ ⊢
      ∃ A' : List EntryModel, srvRLogLb (lateRN γ nm) A' ∗ idRows γ nm (uint.Z s'.eff) (uint.Z s'.p) ∗
        ⌜kvModel nm.γk A' = kvModel nm.γk A ∧ ixLinkOk s' (uint.Z nm.ai0 + A'.length)⌝) :
    (unbumpWit (GF := GF) γw ∗ R) ∗ consLk γ0 (srvLink γ γw) s ⊢
      |==> (unbumpWit γw ∗ consLk γ0 (srvLink γ γw) s') := by
  iintro ⟨⟨Hu, HR⟩, HL⟩
  iunfold consLk at HL
  iunfold consLk
  iunfold unbumpWit at Hu
  icases Hu with ⟨%nm', #Hp', Hu⟩
  icases HL with (HB | ⟨He, HI⟩)
  · iexfalso; iapply srvLink_B_pub γ γw nm' $$ [$Hp' $HB]
  rw [srvLink_IL, srvLink_IL]
  icases HI with ⟨%nm, #Hp, HL⟩
  iunfold latePub at Hp Hp'
  icombine Hp Hp' gives %Hn
  obtain ⟨-, Hn⟩ := Hn
  have Hn' := Option.some_inj.mp Hn
  subst nm'
  icases HL with (⟨HL, Hf⟩ | HL)
  rotate_left
  · imodintro
    isplitl [Hu]
    · iunfold unbumpWit; iexists nm; iunfold latePub; iframe Hp Hu
    iright; iframe He; iexists nm; iunfold latePub; iframe Hp; iright
    iunfold lentAt at HL
    iunfold lentAt
    icases HL with ⟨-, HL⟩
    iframe HL
    ipureintro; exact hpd
  iunfold ixLinkAt at HL
  icases HL with ⟨%pd, %A, Hm, #Hlb, Hc, %Hok, #Hr, Hb⟩
  icases Hb with (⟨-, Hb⟩ | ⟨%Hle, Hb⟩)
  · iexfalso
    iapply (token_exclusive (GF := GF) nm.γu) $$ Hu Hb
  ihave #Hp2 : latePub γw nm $$ []
  · iunfold latePub; iexact Hp
  icases h nm A $$ [$HR $Hp2 $Hlb $Hr] with ⟨%A', #Hlb', #Hr', %Heq, %Hok'⟩
  · ipureintro; exact ⟨Hok, Hle⟩
  imod mono_nat_own_update (uint.nat s'.p) hp $$ Hc with ⟨Hc, -⟩
  imodintro
  isplitl [Hu]
  · iunfold unbumpWit; iexists nm; iunfold latePub; iframe Hp Hu
  iright
  iframe He
  iexists nm
  iunfold latePub
  iframe Hp
  ileft
  iframe Hf
  iunfold ixLinkAt
  iexists pd, A'
  rw [Heq]
  iframe Hm Hlb' Hc Hr'
  isplitr
  · ipureintro
    exact Hok'
  iright
  iframe Hb
  ipureintro
  unfold ixLinkOk at Hok'
  rcases Hok' with h' | ⟨h', _⟩
  · omega
  · rw [hpd] at h'; exact absurd h' (by decide)

/-- (d6 §13.5's Q3, option (a); d6 a5, gap (i)) **A skipped entry leaves an identity row** (`skip_doneR` at `R`:
`p := i = p + 1`, nothing in flight): `R` (the skipped entry's "KV step is the identity" fact) gives the row of
`i` at the published names, so the rows cover `(eff, i]`; the prefix stays, its end in `[eff, p] ⊆ [eff, i]`. A
later close then reaches its entry from any prefix ending in `[eff, p]` (`idRows_agree`). -/
theorem lkStep_srvLink_skipId (γ0 : ApplyNames) (γ : SrvRaft) (γw : GName) (R : IProp GF) (s : ApplyState)
    (i : w64) (hp : s.pending = false) (hi : uint.Z i = uint.Z s.p + 1)
    (h : ∀ nm : SrvLate, R ∗ latePub γw nm ⊢ idRow γ nm (uint.Z i)) :
    lkStep γ0 (srvLink (GF := GF) γ γw) R s { s with p := i } :=
  lkStep_of_IL γ0 _ R s _ (by
    rw [srvLink_IL, srvLink_IL]
    unfold ixLinkAt
    iintro ⟨HR, %nm, #Hp, HL⟩
    icases HL with (⟨⟨%pd, %A, Hm, #Hlb, Hc, %Hok, #Hr, Hb⟩, Hf⟩ | HL)
    rotate_left
    · imodintro; iexists nm; iframe Hp; iright; iapply lentAt_mono nm s { s with p := i } (fun h => h) $$ HL
    have hle : uint.Z s.eff ≤ uint.Z nm.ai0 + A.length ∧ uint.Z nm.ai0 + A.length ≤ uint.Z s.p := by
      unfold ixLinkOk at Hok
      rcases Hok with Hok | ⟨Hpd, _⟩
      · exact Hok
      · rw [hp] at Hpd; exact absurd Hpd (by decide)
    icases Hb with (⟨%Hb, -⟩ | ⟨-, Hb⟩)
    · exfalso; omega
    ihave #Hi := h nm $$ [$HR $Hp]
    imod mono_nat_own_update (uint.nat i) (by word) $$ Hc with ⟨Hc, -⟩
    imodintro
    iexists nm
    iframe Hp
    ileft
    iframe Hf
    iexists pd, A
    iframe Hm Hlb Hc
    isplitr
    · ipureintro
      unfold ixLinkOk
      left; dsimp only; omega
    isplitr [Hb]
    · iapply idRows_snoc γ nm _ _ _ hi $$ [$Hr $Hi]
    iright
    iframe Hb
    ipureintro; dsimp only; omega)

/-- (d6 a5, gap (i)) **The close of an entry whose KV step is the identity** (`writes_doneR` with no bump: `eff = p =
k = p + 1`, the link not in its pending disjunct, `hnb`): `R` gives, at the published names, a committed prefix
ending at `k` and the row of `k`; that prefix's predecessor ends at `p`, so its KV model is the linked prefix's
(`idRows_agree`), and the mirror is re-linked to it. The new range `(k, k]` is empty. -/
theorem lkStep_srvLink_closeId (γ0 : ApplyNames) (γ : SrvRaft) (γw : GName) (R : IProp GF) (s : ApplyState)
    (hk : uint.Z s.k = uint.Z s.p + 1)
    (h : ∀ nm : SrvLate, R ∗ latePub γw nm ⊢
      ∃ Ak : List EntryModel, srvRLogLb (lateRN γ nm) Ak ∗ idRow γ nm (uint.Z s.k) ∗
        ⌜uint.Z nm.ai0 + Ak.length = uint.Z s.k⌝) :
    (unbumpWit (GF := GF) γw ∗ R) ∗ consLk γ0 (srvLink γ γw) s ⊢
      |==> (unbumpWit γw ∗ consLk γ0 (srvLink γ γw) { k := s.k, p := s.k, eff := s.k, pending := false }) :=
  lkStep_srvLink_relink γ0 γ γw R s _ (by dsimp only; word) rfl (fun nm A => by
    iintro ⟨HR, #Hp, #Hlb, #Hr, %Hok2⟩
    obtain ⟨Hok, he⟩ := Hok2
    icases h nm $$ [$HR $Hp] with ⟨%Ak, #Hlk, #Hik, %Hend⟩
    have hlo : uint.Z s.eff ≤ uint.Z nm.ai0 + A.length := by
      unfold ixLinkOk at Hok; rcases Hok with Hok | ⟨_, Hok⟩ <;> omega
    have hpos : 0 < Ak.length := by omega
    iunfold idRow at Hik
    ihave %Hid' := Hik $$ Hlk []
    · ipureintro; exact Hend
    ihave #Hlk' := srvRLogLb_mono (lateRN γ nm) Ak.dropLast Ak (List.dropLast_prefix Ak) $$ Hlk
    ihave %Hag := idRows_agree γ nm (uint.Z s.eff) (uint.Z s.p) A Ak.dropLast ⟨hlo, he⟩
      ⟨by rw [List.length_dropLast]; omega, by rw [List.length_dropLast]; omega⟩ $$ [$Hr $Hlb $Hlk']
    iexists Ak
    iframe Hlk
    isplitl
    · unfold idRows
      imodintro
      iintro %j %hj
      exfalso; dsimp only at hj; omega
    ipureintro
    refine ⟨by rw [Hid', Hag], ?_⟩
    unfold ixLinkOk
    left; dsimp only; omega)

/-- (d6 a5, gap (i)) **Reading the mirror's model off the link** (the image law's step "the link gives `σ.log =
kvModel A`", with the prefix's end anywhere in `[eff, p]`): when the link is not in its pending disjunct (`hnb`),
its eighth of the mirror is at the KV model of any committed prefix `B` ending in `[eff, p]`; the way back gives
the link. -/
theorem ixLinkAt_model (γ : SrvRaft) (nm : SrvLate) (s : ApplyState) (B : List EntryModel)
    (hB : uint.Z s.eff ≤ uint.Z nm.ai0 + B.length ∧ uint.Z nm.ai0 + B.length ≤ uint.Z s.p)
    (hnb : ∀ e : Int, ixLinkOk s e → e ≤ uint.Z s.p) :
    ixLinkAt (GF := GF) γ nm s ∗ srvRLogLb (lateRN γ nm) B ⊢
      ∃ pd : Option (List mvcc.Change), ghostVar nm.γs.st (1 : Qp).half.half.half (kvModel nm.γk B, pd) ∗
        (ghostVar nm.γs.st (1 : Qp).half.half.half (kvModel nm.γk B, pd) -∗ ixLinkAt γ nm s) := by
  unfold ixLinkAt
  iintro ⟨⟨%pd, %A, Hm, #Hlb, Hc, %Hok, #Hr, Hb⟩, #HB⟩
  have he := hnb _ Hok
  have hlo : uint.Z s.eff ≤ uint.Z nm.ai0 + A.length := by
    unfold ixLinkOk at Hok; rcases Hok with Hok | ⟨_, Hok⟩ <;> omega
  ihave %Hag := idRows_agree γ nm (uint.Z s.eff) (uint.Z s.p) A B ⟨hlo, he⟩ hB $$ [$Hr $Hlb $HB]
  rw [← Hag]
  iexists pd
  iframe Hm
  iintro Hm
  iexists pd, A
  iframe Hm Hlb Hc Hr
  isplitr
  · ipureintro; exact Hok
  iexact Hb

/-! ### The link at a KV bump (d6 a5, part 2: what `au_end_tie` will do with the link's eighth) -/

/-- (d6 a5, part 2) **The link's eighth moves with a KV write's pending changes** (`au_end_tie`'s notify step, and
its commit step of an empty write, which leaves the log): the eighth is at the KV model of the linked prefix with
any pending component, so it can be taken at its value `x` and given back at `(x.1, pd')` for any `pd'`. -/
theorem ixLinkAt_pend (γ : SrvRaft) (nm : SrvLate) (s : ApplyState) :
    ixLinkAt (GF := GF) γ nm s ⊢
      ∃ x : mvcc.Log × Option (List mvcc.Change), ghostVar nm.γs.st (1 : Qp).half.half.half x ∗
        ∀ pd' : Option (List mvcc.Change), ghostVar nm.γs.st (1 : Qp).half.half.half (x.1, pd') -∗
          ixLinkAt γ nm s := by
  unfold ixLinkAt
  iintro ⟨%pd, %A, Hm, #Hlb, Hc, %Hok, #Hr, Hb⟩
  iexists (kvModel nm.γk A, pd)
  iframe Hm
  iintro %pd' Hm
  iexists pd', A
  iframe Hm Hlb Hc Hr
  isplitr
  · ipureintro; exact Hok
  iexact Hb

/-- (d6 a5, part 2) **The link at a KV bump** (`au_end_tie`'s commit step of a non-empty write, option (A)): with the
entry in flight (`hpd`) and the entry's target, a committed prefix `At` whose predecessor is applied (`srvNxT`'s
counter bound), the link's eighth is at the KV model of its prefix `A`; if the target's model is `A`'s with the
write's revision committed, the target ends exactly at `p + 1`, so the eighth goes to it in the link's pending
disjunct. The target ends past the linked prefix (its model is longer; committed prefixes are comparable) and past `p`
(the identity rows make every prefix ending in `[eff, p]` have `A`'s model: `idRows_agree`), and at most at `p + 1`
(the counter); in the pending disjunct already, `A` ends at `p + 1` and the target could not end past it. (Round 2,
the Finding 4 closure (a)) The link, which ended at most at `p`, held the bump witness `token nm.γb`: the bump hands it
out, and it is what the entry's close takes (`bumpWit`, `lkStep_srvLink_doneBumped`). -/
theorem ixLinkAt_bump (γ : SrvRaft) (nm : SrvLate) (s : ApplyState) (At : List EntryModel)
    (pend : List mvcc.Change) (hpd : s.pending = true) (hne : pend ≠ []) :
    ixLinkAt (GF := GF) γ nm s ∗ srvRLogLb (lateRN γ nm) At ∗
      monoNatLbOwn nm.γp (uint.nat nm.ai0 + At.length - 1) ∗ token nm.γu ⊢
      ∃ x : mvcc.Log × Option (List mvcc.Change), ghostVar nm.γs.st (1 : Qp).half.half.half x ∗
        (⌜kvModel nm.γk At = mvcc.commitLog x.1 pend⌝ -∗ ∀ pd' : Option (List mvcc.Change),
          ghostVar nm.γs.st (1 : Qp).half.half.half (kvModel nm.γk At, pd') -∗ ixLinkAt γ nm s ∗ token nm.γb) := by
  unfold ixLinkAt
  iintro ⟨⟨%pd, %A, Hm, #Hlb, Hc, %Hok, #Hr, Hb⟩, #HAt, #HltP, Hu⟩
  iexists (kvModel nm.γk A, pd)
  iframe Hm
  iintro %Hmod %pd' Hm'
  ihave %Hle := monoNatLbOwn_valid nm.γp 1 _ _ $$ Hc HltP
  ihave %Hcmp := srvRLogLb_prefix (lateRN γ nm) A At $$ [Hlb HAt]
  · iframe Hlb HAt
  have hlen : (kvModel nm.γk At).length = (kvModel nm.γk A).length + 1 := by
    rw [Hmod]; simp [mvcc.commitLog, hne]
  have hlt : A.length < At.length := by
    rcases Hcmp with h | h
    · rcases Nat.lt_or_ge A.length At.length with h' | h'
      · exact h'
      · exfalso
        have he : A = At := h.eq_of_length (by have := h.length_le; omega)
        subst he; omega
    · exfalso
      have := (kvModel_prefix nm.γk At A h).length_le
      omega
  have hup : uint.Z nm.ai0 + At.length ≤ uint.Z s.p + 1 := by
    have := Hle.2; word
  unfold ixLinkOk at Hok
  rcases Hok with Hok | ⟨-, Hok⟩
  · icases Hb with (⟨%Hb, -⟩ | ⟨-, Hb⟩)
    · exfalso; omega
    by_cases hp : uint.Z nm.ai0 + At.length ≤ uint.Z s.p
    · ihave %Hag := idRows_agree γ nm (uint.Z s.eff) (uint.Z s.p) A At Hok ⟨by omega, hp⟩ $$ [$Hr $Hlb $HAt]
      exfalso
      have := congrArg List.length Hag
      omega
    · isplitr [Hb]
      · iexists pd', At
        iframe Hm' HAt Hc Hr
        isplitr
        · ipureintro
          unfold ixLinkOk
          right; exact ⟨hpd, by omega⟩
        ileft
        iframe Hu
        ipureintro; omega
      iexact Hb
  · exfalso; omega

/-! ### Publication and reading the published link -/

/-- (d6 §13.10.4's publication) **The server publishes the late slot**, holding the other half of it at
`none`: the link, which is in its boot part (the published part is refuted by that half), goes to its live part
at the names `nm`, given the boot's end and the mirror linked at the protocol's state `s` (with the lend flag's half
at `false`, d6 round (B) B2); the server keeps the slot published. In `NewServer`, inside `consInv` (`applyN`), before
the apply thread starts. -/
theorem srvLink_publish (E : CoPset) (γ0 : ApplyNames) (γ : SrvRaft) (γw : GName) (nm : SrvLate) (s : ApplyState) :
    dghostVar (GF := GF) γw (DFrac.own (1 : Qp).half) (none : Option SrvLate) ∗
      consLk γ0 (srvLink γ γw) s ∗ bootEnded γ0 ∗ ixLinkAt γ nm s ∗ ghostVar nm.γlend (1 : Qp).half false ⊢
      |={E}=> consLk γ0 (srvLink γ γw) s ∗ latePub γw nm := by
  iintro ⟨Hw, HL, #He, Hix, Hf⟩
  iunfold consLk at HL
  iunfold consLk
  icases HL with (HB | ⟨-, HI⟩)
  · rw [srvLink_B] at *
    imod dghostVar_update_halves (some nm) γw none none $$ Hw HB with ⟨Hw, -⟩
    imod dghostVar_persist γw _ _ $$ Hw with #Hw
    imodintro
    iunfold latePub
    iframe Hw
    iright
    iframe He
    rw [srvLink_IL]
    iexists nm
    iunfold latePub
    iframe Hw
    ileft
    iframe Hix Hf
  · iexfalso
    try rw [srvLink_IL] at *
    icases HI with ⟨%nm', Hp, -⟩
    iunfold latePub at Hp
    icombine Hw Hp gives %Hc
    obtain ⟨-, h⟩ := Hc
    exact absurd h (by simp)

/-- (d6 §13.10.4's law, step 4) **Reading the published link**: with the slot published at `nm`, the link at
the state `s` is its live part at `nm` (linked at `s`, or lent: d6 round (B) B2); the way back takes either at any
state. -/
theorem srvLink_open (γ0 : ApplyNames) (γ : SrvRaft) (γw : GName) (nm : SrvLate) (s : ApplyState) :
    latePub (GF := GF) γw nm ∗ consLk γ0 (srvLink γ γw) s ⊢
      ((ixLinkAt γ nm s ∗ ghostVar nm.γlend (1 : Qp).half false) ∨ lentAt nm s) ∗
      ∀ s' : ApplyState, ((ixLinkAt γ nm s' ∗ ghostVar nm.γlend (1 : Qp).half false) ∨ lentAt nm s') -∗
        consLk γ0 (srvLink γ γw) s' := by
  iintro ⟨#Hp, HL⟩
  iunfold consLk at HL
  icases HL with (HB | ⟨#He, HI⟩)
  · iexfalso
    iapply srvLink_B_pub γ γw nm $$ [$Hp $HB]
  try rw [srvLink_IL] at *
  icases HI with ⟨%nm', #Hp', Hix⟩
  iunfold latePub at Hp Hp'
  icombine Hp Hp' gives %Hc
  obtain ⟨-, h⟩ := Hc
  cases h
  iframe Hix
  iintro %s' Hix'
  iunfold consLk
  iright
  iframe He
  rw [srvLink_IL]
  iexists nm
  iunfold latePub
  iframe Hp Hix'

/-- (d6 round 2, part 2) **The published link inside the protocol invariant, at the apply thread's state**: with the
late slot published at `nm` and the apply thread's half of the protocol's state at `s`, the invariant's link is
`ixLinkAt γ nm s` (the invariant is not frozen: the thread's half refutes that; (d6 round (B) B2) not lent: an entry is in
flight, `hpd`), with the way back. What the tie's builders (`au_end_tie_link`) open the invariant with. -/
theorem consInv_srvLink_at (γ0 : ApplyNames) (Rw : TRow GF) (γ : SrvRaft) (γw : GName) (nm : SrvLate)
    (s : ApplyState) (hpd : s.pending = true) :
    latePub (GF := GF) γw nm ∗ consInv γ0 Rw (srvLink γ γw) ∗ ghostVar γ0.st (1 : Qp).half s ⊢
      ghostVar γ0.st (1 : Qp).half s ∗ ixLinkAt γ nm s ∗ (ixLinkAt γ nm s -∗ consInv γ0 Rw (srvLink γ γw)) := by
  iintro ⟨#Hp, Hi, Hst⟩
  iunfold consInv at Hi
  icases Hi with ⟨%π, %l, %s0, %mi, %w, Hc, Hi, Hr, #Hir, HL⟩
  icases Hi with (Hi | Hfz)
  rotate_left
  · iexfalso; iapply frozen_thread_false $$ [$Hfz $Hst]
  iunfold consInvAt at Hi
  icases Hi with ⟨Hk, Hs, Hrest⟩
  icombine Hst Hs gives %Heq
  obtain ⟨_, rfl⟩ := Heq
  ihave ⟨Hix, Hback⟩ := srvLink_open γ0 γ γw nm s $$ [$Hp $HL]
  icases Hix with (⟨Hix, Hf⟩ | Hlent)
  rotate_left
  · iunfold lentAt at Hlent
    icases Hlent with ⟨%h, -⟩
    exfalso; rw [hpd] at h; exact absurd h (by decide)
  iframe Hst Hix
  iintro Hix
  iunfold consInv
  iexists π, l, s, mi, w
  iframe Hc Hr Hir
  isplitl [Hk Hs Hrest]
  · ileft
    iunfold consInvAt
    iframe Hk Hs Hrest
  iapply Hback $$ [Hix Hf]
  ileft
  iframe Hix Hf

/-! ### Gap (ii) in Go's order: the snapshot's swap lends the link, its restore re-forms it (d6 round (B) B2) -/

/-- (d6 round (B) B2, gap (ii)) **What the snapshot's swap lends to the apply thread** besides the mirror's eighth: the
counter's authority at the old applied index `n`, the bump token (the link was not pending) and the lend flag's half at
`true`. -/
def lentOut (γw : GName) (nm : SrvLate) (n : Nat) : IProp GF :=
  iprop(latePub γw nm ∗ monoNatAuthOwn nm.γp 1 n ∗ token nm.γb ∗ ghostVar nm.γlend (1 : Qp).half true)

/-- (d6 round (B) B2, gap (ii)) **The snapshot's swap lends the link** (`ci_swap_auG`'s wand, at `ci.SetBackend`): with
the apply thread's half of the lend flag at `false` and nothing in flight, the link at the old state `s` (published, not
lent) gives the apply thread its contents (the mirror's eighth at some value, and `lentOut`), and the link at the new state
`s'` is its lent arm. -/
theorem srvLink_lend (γ0 : ApplyNames) (γ : SrvRaft) (γw : GName) (s s' : ApplyState)
    (hps : s.pending = false) (hps' : s'.pending = false) :
    lendHalf (GF := GF) γw false ∗ consLk γ0 (srvLink γ γw) s ⊢
      |==> (consLk γ0 (srvLink γ γw) s' ∗ ∃ (nm : SrvLate) (v : mvcc.Log × Option (List mvcc.Change)),
        ghostVar nm.γs.st (1 : Qp).half.half.half v ∗ lentOut γw nm (uint.nat s.p)) := by
  iintro ⟨Hh, HL⟩
  iunfold lendHalf at Hh
  icases Hh with ⟨%nm, #Hp, Hh⟩
  iunfold consLk at HL
  icases HL with (HB | ⟨#He, HI⟩)
  · iexfalso; iapply srvLink_B_pub γ γw nm $$ [$Hp $HB]
  rw [srvLink_IL] at *
  icases HI with ⟨%nm', #Hp', HL⟩
  iunfold latePub at Hp Hp'
  icombine Hp Hp' gives %Hn
  obtain ⟨-, Hn⟩ := Hn
  have Hn' := Option.some_inj.mp Hn
  subst nm'
  icases HL with (⟨HL, Hf⟩ | HL)
  rotate_left
  · iunfold lentAt at HL
    icases HL with ⟨-, Ht⟩
    iexfalso
    icombine Hh Ht gives %Hc
    obtain ⟨-, Hc⟩ := Hc
    exact absurd Hc (by decide)
  iunfold ixLinkAt at HL
  icases HL with ⟨%pd, %A, Hm, #Hlb, Hc, %Hok, #Hr, Hb⟩
  icases Hb with (⟨%Hb, -⟩ | ⟨-, Hb⟩)
  · exfalso
    unfold ixLinkOk at Hok
    rcases Hok with Hok | ⟨Hpd, _⟩
    · omega
    · rw [hps] at Hpd; exact absurd Hpd (by decide)
  imod ghostVar_update_halves true nm.γlend false false $$ Hh Hf with ⟨Hh, Hf⟩
  imodintro
  isplitl [Hf]
  · iunfold consLk
    iright
    iframe He
    rw [srvLink_IL]
    iexists nm
    iunfold latePub
    iframe Hp
    iright
    iunfold lentAt
    iframe Hf
    ipureintro; exact hps'
  iexists nm, (kvModel nm.γk A, pd)
  iframe Hm
  iunfold lentOut
  iunfold latePub
  iframe Hp Hc Hb Hh

/-- (d6 round (B) B2, gap (ii)) **The snapshot's restore re-forms the link** (`au_restore_tie_link`, at `KV.Restore`): with
what the swap lent, the mirror's eighth at the KV model of a committed prefix `A'` ending in the protocol's `[eff, p]`
(`hok`; `eff = p` after the swap: no identity row), the counter moved from the old applied index `n ≤ p` (`applySnapshot`'s
`p ≤ idx`), the link goes from its lent arm back to `ixLinkAt` at the current state `s1`, and the apply thread's half of the
lend flag comes back at `false`. -/
theorem srvLink_relink_restore (γ0 : ApplyNames) (γ : SrvRaft) (γw : GName) (nm : SrvLate) (n : Nat) (s1 : ApplyState)
    (A' : List EntryModel) (pd : Option (List mvcc.Change))
    (hn : n ≤ uint.nat s1.p) (hok : ixLinkOk s1 (uint.Z nm.ai0 + A'.length)) (he : s1.eff = s1.p) :
    lentOut (GF := GF) γw nm n ∗ ghostVar nm.γs.st (1 : Qp).half.half.half (kvModel nm.γk A', pd) ∗
      srvRLogLb (lateRN γ nm) A' ∗ consLk γ0 (srvLink γ γw) s1 ⊢
      |==> (consLk γ0 (srvLink γ γw) s1 ∗ lendHalf γw false) := by
  iintro ⟨Ho, Hm, #Hlb, HL⟩
  iunfold lentOut at Ho
  icases Ho with ⟨#Hp, Hc, Hb, Hh⟩
  iunfold consLk at HL
  icases HL with (HB | ⟨#He, HI⟩)
  · iexfalso; iapply srvLink_B_pub γ γw nm $$ [$Hp $HB]
  rw [srvLink_IL] at *
  icases HI with ⟨%nm', #Hp', HL⟩
  iunfold latePub at Hp Hp'
  icombine Hp Hp' gives %Hn
  obtain ⟨-, Hn⟩ := Hn
  have Hn' := Option.some_inj.mp Hn
  subst nm'
  icases HL with (⟨-, Hf⟩ | HL)
  · iexfalso
    icombine Hh Hf gives %Hc
    obtain ⟨-, Hc⟩ := Hc
    exact absurd Hc (by decide)
  iunfold lentAt at HL
  icases HL with ⟨%Hpd1, Hf⟩
  imod ghostVar_update_halves false nm.γlend true true $$ Hh Hf with ⟨Hh, Hf⟩
  imod mono_nat_own_update (uint.nat s1.p) hn $$ Hc with ⟨Hc, -⟩
  imodintro
  isplitl [Hm Hc Hb Hf]
  · iunfold consLk
    iright
    iframe He
    rw [srvLink_IL]
    iexists nm
    iunfold latePub
    iframe Hp
    ileft
    iframe Hf
    iunfold ixLinkAt
    iexists pd, A'
    iframe Hm Hlb Hc
    isplitr
    · ipureintro; exact hok
    isplitr [Hb]
    · unfold idRows
      imodintro
      iintro %j %hj
      exfalso; rw [he] at hj; omega
    iright
    iframe Hb
    ipureintro
    unfold ixLinkOk at hok
    rcases hok with h' | ⟨h', _⟩
    · omega
    · rw [Hpd1] at h'; exact absurd h' (by decide)
  iunfold lendHalf
  iexists nm
  iunfold latePub
  iframe Hp Hh

/-- (d6 §13.12.5, option A) **The server's entry target witness** (`AEnv.NxT`'s instance): a committed prefix `At`
with the KV model `l` whose predecessor is applied (the protocol's `p` is at least `ai0 + |At| - 1`, the counter's
lower bound): so `At` is the applied prefix and one entry more, the one the commit belongs to. -/
def srvNxT (γ : SrvRaft) (γw : GName) (l : mvcc.Log) : IProp GF :=
  iprop(∃ (nm : SrvLate) (At : List EntryModel), latePub γw nm ∗
    srvRLogLb (⟨γ, nm.pre, nm.ai0⟩ : ServerRaftNames) At ∗
    monoNatLbOwn nm.γp (uint.nat nm.ai0 + At.length - 1) ∗ ⌜kvModel nm.γk At = l⌝)

instance srvNxT_persistent (γ : SrvRaft) (γw : GName) (l : mvcc.Log) :
    Persistent (srvNxT (GF := GF) γ γw l) := by
  unfold srvNxT; infer_instance

instance srvNxT_timeless (γ : SrvRaft) (γw : GName) (l : mvcc.Log) :
    Timeless (srvNxT (GF := GF) γ γw l) := by
  unfold srvNxT; infer_instance

/-- (d6 round 2, part 2) **The link at a write's commit step** (`au_end_tie_link`): with the entry in flight (`hpd`), the
link's eighth of the mirror is at some `x`; once `x`'s log is the store's `l`, the eighth goes to the committed log
`commitLog l pend`. An empty commit leaves the log (`ixLinkAt_pend`); a non-empty one is a bump, to the entry's target
(`srvNxT`, `ixLinkAt_bump`), and hands out the bump witness. -/
theorem ixLinkAt_commit (γ : SrvRaft) (γw : GName) (nm : SrvLate) (s : ApplyState) (pend : List mvcc.Change)
    (l : mvcc.Log) (hpd : s.pending = true) :
    latePub (GF := GF) γw nm ∗ ixLinkAt γ nm s ∗ □ (⌜pend ≠ []⌝ -∗ srvNxT γ γw (mvcc.commitLog l pend)) ∗
      token nm.γu ⊢
      ∃ x : mvcc.Log × Option (List mvcc.Change), ghostVar nm.γs.st (1 : Qp).half.half.half x ∗
        (⌜x.1 = l⌝ -∗ ghostVar nm.γs.st (1 : Qp).half.half.half (mvcc.commitLog l pend, (none : Option (List mvcc.Change))) -∗
          ixLinkAt γ nm s ∗ ((⌜pend = []⌝ ∗ unbumpWit γw) ∨ bumpWit γw)) := by
  iintro ⟨#Hp, Hix, #Hnt, Hu⟩
  by_cases hpe : pend = []
  · subst hpe
    icases ixLinkAt_pend γ nm s $$ Hix with ⟨%x, Hl, Hlb⟩
    iexists x
    iframe Hl
    iintro %hx Hl
    have hcl : mvcc.commitLog l ([] : List mvcc.Change) = x.1 := by
      rw [hx]; unfold mvcc.commitLog; simp
    rw [hcl]
    ihave Hix := Hlb $$ %none Hl
    iframe Hix
    ileft
    isplitr
    · ipureintro; rfl
    iunfold unbumpWit; iexists nm; iframe Hp Hu
  · ihave Hn := Hnt $$ %hpe
    iunfold srvNxT at Hn
    icases Hn with ⟨%nm', %At, #Hp', #HAt, #HltP, %Hmod⟩
    iunfold latePub at Hp Hp'
    icombine Hp Hp' gives %Hn
    obtain ⟨-, Hn⟩ := Hn
    have Hn' := Option.some_inj.mp Hn
    subst nm'
    icases ixLinkAt_bump γ nm s At pend hpd hpe $$ [$Hix $HAt $HltP $Hu] with ⟨%x, Hl, Hlb⟩
    iexists x
    iframe Hl
    iintro %hx Hl
    rw [← Hmod]
    ihave ⟨Hix, Ht⟩ := Hlb $$ %(by rw [Hmod, hx]) %none Hl
    iframe Hix
    iright
    iunfold bumpWit
    iexists nm
    iunfold latePub
    iframe Hp Ht

end defs

/-! ## (#90 R2, design (d)) The cluster's KV-names pin -/

section kvPin
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- (#90 R2, design (d), coordinator-E #84 7643699076) **The cluster's KV-names pin** (persistent): the name
`γ.kvp` holds the cluster's KV names `γk` (`DistView.kv`), allocated once per cluster with the cluster's names
(`srvClusterBoot_allocGW`, `srvClusterBootOn_allocG`; here, beside `kvNames_countable`, which the pin needs); `srvNet`'s renewal promise is stated behind it. -/
def srvKvPin (γ : SrvRaft) (γk : KVNames) : IProp GF := dghostVar γ.kvp DfracDiscarded γk

instance srvKvPin_persistent (γ : SrvRaft) (γk : KVNames) : Persistent (srvKvPin (GF := GF) γ γk) := by
  unfold srvKvPin; infer_instance

/-- (#90 R2, design (d)) **A member's tie to the cluster's pin** (persistent): its KV names `γk` are `kvCongr` to the
pinned ones, so a promise transfers between them (`validUntilUnderK_kvCongr`). (#90 R2 (B), the forwarded 404,
E #84 7679383217) It also keeps the auth flag `au` (which `kvCongr` does not), so the leader's not-found evidence
(`au = true ∨ revokedK id`) crosses the pin. -/
def srvKvTie (γ : SrvRaft) (γk : KVNames) : IProp GF :=
  iprop(∃ γk' : KVNames, srvKvPin γ γk' ∗ ⌜kvCongr γk γk' ∧ γk.au = γk'.au⌝)

instance srvKvTie_persistent (γ : SrvRaft) (γk : KVNames) : Persistent (srvKvTie (GF := GF) γ γk) := by
  unfold srvKvTie; infer_instance

/-- The cluster's own KV names are tied to its pin. -/
theorem srvKvTie_of_pin (γ : SrvRaft) (γk : KVNames) : srvKvPin (GF := GF) γ γk ⊢ srvKvTie γ γk := by
  iintro #H
  iunfold srvKvTie
  iexists γk
  iframe H
  ipureintro
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Iff.rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

/-- A tie moves along `kvCongr` and the auth flag (a restarted member's names, `restartNames`). -/
theorem srvKvTie_congr {γ : SrvRaft} {γk γk' : KVNames} (h : kvCongr γk' γk) (hau : γk'.au = γk.au) :
    srvKvTie (GF := GF) γ γk ⊢ srvKvTie γ γk' := by
  iintro #H
  iunfold srvKvTie at H
  icases H with ⟨%γp, #Hp, %hc⟩
  iunfold srvKvTie
  iexists γp
  iframe Hp
  ipureintro
  obtain ⟨hc, hau'⟩ := hc
  refine ⟨?_, hau.trans hau'⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17⟩ := h
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17⟩ := hc
  exact ⟨a1.trans b1, a2.trans b2, a3.trans b3, a4.trans b4, a5.trans b5, a6.trans b6, a7.trans b7,
    a8.trans b8, a9.trans b9, a10.trans b10, a11.trans b11, a12.trans b12, a13.trans b13, a14.trans b14,
    a15.trans b15, a16.trans b16, a17.trans b17⟩

end kvPin

end EtcdGrove
end Perennial
