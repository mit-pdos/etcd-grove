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
(`lkStep_srvLink_skip`, or re-linked to the prefix ending at it, `lkStep_srvLink_skipId`: Q3's option (a)),
the deferred index advance (`lkStep_srvLink_advance`), and the entry's close after its
bump (`lkStep_srvLink_doneBumped`) or, for an entry whose KV step is the identity, with the prefix extended
(`lkStep_srvLink_relink`: 13.5's Q3). Lean-first.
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

instance kvNames_countable : Pos.Countable KVNames :=
  countableOfLeftInverse
    (fun x => (x.st, x.c0, x.ch0, x.log0, x.cok, x.hi, x.ids, x.hist, x.rlog, x.cret, x.lm, x.gps, x.wlg,
      x.lp, x.rt, x.clk, x.dep))
    (fun t => ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.1,
      t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.1,
      t.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩)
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

instance srvLate_countable : Pos.Countable SrvLate :=
  countableOfLeftInverse (fun x => (x.γs, x.γk, x.pre, x.ai0, x.γp))
    (fun t => ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩) (fun x => by cases x; rfl)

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

/-- The link's pure part: the committed prefix's end `e = ai0 + |A|` reaches into `[eff, p]`, or one past `p`
while the entry's writes are pending (between the bump and the entry's close). -/
def ixLinkOk (s : ApplyState) (e : Int) : Prop :=
  (uint.Z s.eff ≤ e ∧ e ≤ uint.Z s.p) ∨ (s.pending = true ∧ e = uint.Z s.p + 1)

/-- (B2, d6 §13.5's `ixLink` at the published names) **The store's mirror linked to the protocol's state**:
an eighth of the mirror `nm.γs.st` at the KV model of a committed prefix `A` (with some pending changes),
whose end is linked to `s` (`ixLinkOk`). (d6 §13.12.5) With the authority of the counter of `s.p` (`nm.γp`): `p` only
moves forward, so a lower bound of it (`srvNxT`'s) is persistent. -/
def ixLinkAt (γ : SrvRaft) (nm : SrvLate) (s : ApplyState) : IProp GF :=
  iprop(∃ (pd : Option (List mvcc.Change)) (A : List EntryModel),
    ghostVar nm.γs.st (1 : Qp).half.half.half (kvModel nm.γk A, pd) ∗
    srvRLogLb (⟨γ, nm.pre, nm.ai0⟩ : ServerRaftNames) A ∗
    monoNatAuthOwn nm.γp 1 (uint.nat s.p) ∗
    ⌜ixLinkOk s (uint.Z nm.ai0 + A.length)⌝)

instance ixLinkAt_timeless (γ : SrvRaft) (nm : SrvLate) (s : ApplyState) :
    Timeless (ixLinkAt (GF := GF) γ nm s) := by
  unfold ixLinkAt; infer_instance

/-- (B2, d6 §13.10.4 with the boot part of §13.10.7) **The server's link**: the boot part is half of the late
slot `γw` at `none`, the live part the slot published at some names with the mirror linked at them. -/
def srvLink (γ : SrvRaft) (γw : GName) : TLink GF :=
  ⟨dghostVar γw (DFrac.own (1 : Qp).half) (none : Option SrvLate),
   fun s => iprop(∃ nm : SrvLate, latePub γw nm ∗ ixLinkAt γ nm s),
   by infer_instance,
   fun _ => by infer_instance⟩

theorem srvLink_IL (γ : SrvRaft) (γw : GName) (s : ApplyState) :
    (srvLink (GF := GF) γ γw).IL s = iprop(∃ nm : SrvLate, latePub γw nm ∗ ixLinkAt γ nm s) := rfl

/-! ### The link's moves -/

/-- The live part moves along any step that keeps the applied index and the link's pure part. -/
theorem srvLink_IL_mono (γ : SrvRaft) (γw : GName) (s s' : ApplyState) (hp : s'.p = s.p)
    (h : ∀ e : Int, ixLinkOk s e → ixLinkOk s' e) :
    (srvLink (GF := GF) γ γw).IL s ⊢ (srvLink γ γw).IL s' := by
  rw [srvLink_IL, srvLink_IL]
  unfold ixLinkAt
  iintro ⟨%nm, #Hp, %pd, %A, Hm, #Hlb, Hc, %Hok⟩
  iexists nm
  iframe Hp
  iexists pd, A
  rw [hp]
  iframe Hm Hlb Hc
  ipureintro
  exact h _ Hok

/-- (d6 §13.12.5) The live part moves along any step that does not decrease the applied index and keeps the link's
pure part: the counter of `s.p` moves with it. -/
theorem srvLink_IL_step (γ : SrvRaft) (γw : GName) (s s' : ApplyState) (hp : uint.nat s.p ≤ uint.nat s'.p)
    (h : ∀ e : Int, ixLinkOk s e → ixLinkOk s' e) :
    (srvLink (GF := GF) γ γw).IL s ⊢ |==> (srvLink γ γw).IL s' := by
  rw [srvLink_IL, srvLink_IL]
  unfold ixLinkAt
  iintro ⟨%nm, #Hp, %pd, %A, Hm, #Hlb, Hc, %Hok⟩
  imod mono_nat_own_update (uint.nat s'.p) hp $$ Hc with ⟨Hc, -⟩
  imodintro
  iexists nm
  iframe Hp
  iexists pd, A
  iframe Hm Hlb Hc
  ipureintro
  exact h _ Hok

/-- A step that does not decrease the applied index and keeps the link's pure part keeps the link. -/
theorem lkStep_srvLink (γ0 : ApplyNames) (γ : SrvRaft) (γw : GName) (R : IProp GF) (s s' : ApplyState)
    (hp : uint.nat s.p ≤ uint.nat s'.p) (h : ∀ e : Int, ixLinkOk s e → ixLinkOk s' e) :
    lkStep γ0 (srvLink (GF := GF) γ γw) R s s' :=
  lkStep_of_IL γ0 _ R s s' (by
    iintro ⟨-, HI⟩
    iapply srvLink_IL_step γ γw s s' hp h
    iexact HI)

/-- (d6 §13.10.7's open item) **The server's link moves with the consistent index alone**: its live part does
not read `k`. What `wp_ci_get` and the slow path's store (`ci_load_store_au`) take at runtime. -/
theorem lkMoveK_srvLink (γ0 : ApplyNames) (γ : SrvRaft) (γw : GName) :
    lkMoveK γ0 (srvLink (GF := GF) γ γw) iprop(True) :=
  lkMoveK_of_IL γ0 _ (fun s _ => srvLink_IL_mono γ γw s _ rfl (fun _ h => h))

/-- **The post-lock hook keeps the link** (`hook_set_au`: `k := i`, the writes pending): with nothing in
flight the prefix's end is in `[eff, p]`, and the hook moves neither. -/
theorem lkStep_srvLink_hook (γ0 : ApplyNames) (γ : SrvRaft) (γw : GName) (s : ApplyState) (i : w64) :
    lkStep γ0 (srvLink (GF := GF) γ γw) iprop(True) s { s with k := i, pending := true } :=
  lkStep_srvLink γ0 γ γw _ s _ (Nat.le_refl _) (fun e h => by
    unfold ixLinkOk at h ⊢
    rcases h with h | ⟨_, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨rfl, h⟩)

/-- **A skipped entry keeps the link** (`skip_doneR`: `p := i`, nothing in flight, `p < i`). -/
theorem lkStep_srvLink_skip (γ0 : ApplyNames) (γ : SrvRaft) (γw : GName) (s : ApplyState) (i : w64)
    (hp : s.pending = false) (hlt : uint.Z s.p < uint.Z i) :
    lkStep γ0 (srvLink (GF := GF) γ γw) iprop(True) s { s with p := i } :=
  lkStep_srvLink γ0 γ γw _ s _ (by dsimp only; word) (fun e h => by
    unfold ixLinkOk at h ⊢
    rcases h with h | ⟨h, _⟩
    · left; dsimp only; omega
    · rw [hp] at h; exact absurd h (by decide))

/-- **The deferred advance keeps the link** (`ci_advance_au`: `k := i` alone). -/
theorem lkStep_srvLink_advance (γ0 : ApplyNames) (γ : SrvRaft) (γw : GName) (s : ApplyState) (i : w64) :
    lkStep γ0 (srvLink (GF := GF) γ γw) iprop(True) s { s with k := i } :=
  lkStep_srvLink γ0 γ γw _ s _ (Nat.le_refl _) (fun _ h => h)

/-- **The entry's close after its bump keeps the link** (`writes_doneR`: `eff = p = k`, the writes no longer
pending, where the hook set `k = p + 1`): the bump moved the prefix's end to `p + 1`, the second disjunct, so
it is at `k`; and with no bump (the first disjunct) the prefix's end is in `[eff, p]`, which the close cannot
keep: that case is `lkStep_srvLink_relink`'s. Here the caller knows the bump happened: the link is in its
pending disjunct (`hb`). -/
theorem lkStep_srvLink_doneBumped (γ0 : ApplyNames) (γ : SrvRaft) (γw : GName) (s : ApplyState)
    (hk : uint.Z s.k = uint.Z s.p + 1)
    (hb : ∀ e : Int, ixLinkOk s e → e = uint.Z s.p + 1) :
    lkStep γ0 (srvLink (GF := GF) γ γw) iprop(True) s { k := s.k, p := s.k, eff := s.k, pending := false } :=
  lkStep_srvLink γ0 γ γw _ s _ (by dsimp only; word) (fun e h => by
    have := hb e h
    unfold ixLinkOk
    left; dsimp only; omega)

/-- **A step that re-links the mirror to another committed prefix with the same KV model** (13.5's Q3: the
close of an entry whose KV step is the identity, where no bump moved the prefix): with the resource `R`, every
committed prefix `A` linked at `s` gives a committed prefix `A'` of the same KV model linked at `s'`. The
mirror's eighth is kept as it is. -/
theorem lkStep_srvLink_relink (γ0 : ApplyNames) (γ : SrvRaft) (γw : GName) (R : IProp GF)
    (s s' : ApplyState) (hp : uint.nat s.p ≤ uint.nat s'.p)
    (h : ∀ (nm : SrvLate) (A : List EntryModel),
      R ∗ latePub γw nm ∗ srvRLogLb (⟨γ, nm.pre, nm.ai0⟩ : ServerRaftNames) A ∗
        ⌜ixLinkOk s (uint.Z nm.ai0 + A.length)⌝ ⊢
      ∃ A' : List EntryModel, srvRLogLb (⟨γ, nm.pre, nm.ai0⟩ : ServerRaftNames) A' ∗
        ⌜kvModel nm.γk A' = kvModel nm.γk A ∧ ixLinkOk s' (uint.Z nm.ai0 + A'.length)⌝) :
    lkStep γ0 (srvLink (GF := GF) γ γw) R s s' :=
  lkStep_of_IL γ0 _ R s s' (by
    rw [srvLink_IL, srvLink_IL]
    unfold ixLinkAt
    iintro ⟨HR, %nm, #Hp, %pd, %A, Hm, #Hlb, Hc, %Hok⟩
    icases h nm A $$ [$HR $Hp $Hlb] with ⟨%A', #Hlb', %Heq, %Hok'⟩
    · ipureintro; exact Hok
    imod mono_nat_own_update (uint.nat s'.p) hp $$ Hc with ⟨Hc, -⟩
    imodintro
    iexists nm
    iframe Hp
    iexists pd, A'
    rw [Heq]
    iframe Hm Hlb' Hc
    ipureintro
    exact Hok')

/-- (d6 §13.5's Q3, option (a), approved 2026-12-06) **A skipped entry re-links the mirror to the committed prefix
ending at the entry** (`skip_doneR` at `R`: `p := i`, nothing in flight, `p < i`): `R` (the skipped entry's
"KV step is the identity" fact) turns every committed prefix `A` linked at `s` into one `A'` of the same KV model
ending at `i`. So the prefix's end stays at `p` whenever nothing is in flight, and a later non-bumped close needs
the identity of its own entry alone (where `lkStep_srvLink_skip` leaves the end behind `p`). -/
theorem lkStep_srvLink_skipId (γ0 : ApplyNames) (γ : SrvRaft) (γw : GName) (R : IProp GF) (s : ApplyState)
    (i : w64) (hp : s.pending = false) (hlt : uint.Z s.p < uint.Z i)
    (h : ∀ (nm : SrvLate) (A : List EntryModel),
      R ∗ latePub γw nm ∗ srvRLogLb (⟨γ, nm.pre, nm.ai0⟩ : ServerRaftNames) A ∗
        ⌜ixLinkOk s (uint.Z nm.ai0 + A.length)⌝ ⊢
      ∃ A' : List EntryModel, srvRLogLb (⟨γ, nm.pre, nm.ai0⟩ : ServerRaftNames) A' ∗
        ⌜kvModel nm.γk A' = kvModel nm.γk A ∧ uint.Z nm.ai0 + A'.length = uint.Z i⌝) :
    lkStep γ0 (srvLink (GF := GF) γ γw) R s { s with p := i } :=
  lkStep_srvLink_relink γ0 γ γw R s _ (by dsimp only; word) (fun nm A => by
    iintro ⟨HR, #Hp, #Hlb, %Hok⟩
    icases h nm A $$ [$HR $Hp $Hlb] with ⟨%A', #Hlb', %Heq, %Hend⟩
    · ipureintro; exact Hok
    iexists A'
    iframe Hlb'
    ipureintro
    refine ⟨Heq, ?_⟩
    unfold ixLinkOk at Hok ⊢
    rcases Hok with Hok | ⟨Hpd, _⟩
    · left; dsimp only; omega
    · rw [hp] at Hpd; exact absurd Hpd (by decide))

/-! ### Publication and reading the published link -/

/-- (d6 §13.10.4's publication) **The server publishes the late slot**, holding the other half of it at
`none`: the link, which is in its boot part (the published part is refuted by that half), goes to its live part
at the names `nm`, given the boot's end and the mirror linked at the protocol's state `s`; the server keeps the
slot published. In `NewServer`, inside `consInv` (`applyN`), before the apply thread starts. -/
theorem srvLink_publish (E : CoPset) (γ0 : ApplyNames) (γ : SrvRaft) (γw : GName) (nm : SrvLate) (s : ApplyState) :
    dghostVar (GF := GF) γw (DFrac.own (1 : Qp).half) (none : Option SrvLate) ∗
      consLk γ0 (srvLink γ γw) s ∗ bootEnded γ0 ∗ ixLinkAt γ nm s ⊢
      |={E}=> consLk γ0 (srvLink γ γw) s ∗ latePub γw nm := by
  show dghostVar (GF := GF) γw (DFrac.own (1 : Qp).half) (none : Option SrvLate) ∗
      (dghostVar γw (DFrac.own (1 : Qp).half) (none : Option SrvLate) ∨
        (bootEnded γ0 ∗ ∃ nm' : SrvLate, dghostVar γw DFrac.discard (some nm') ∗ ixLinkAt γ nm' s)) ∗
      bootEnded γ0 ∗ ixLinkAt γ nm s ⊢
      |={E}=> (dghostVar γw (DFrac.own (1 : Qp).half) (none : Option SrvLate) ∨
        (bootEnded γ0 ∗ ∃ nm' : SrvLate, dghostVar γw DFrac.discard (some nm') ∗ ixLinkAt γ nm' s)) ∗
        dghostVar γw DFrac.discard (some nm)
  iintro ⟨Hw, HL, #He, Hix⟩
  icases HL with (HB | ⟨-, %nm', Hp, -⟩)
  · imod dghostVar_update_halves (some nm) γw none none $$ Hw HB with ⟨Hw, -⟩
    imod dghostVar_persist γw _ _ $$ Hw with #Hw
    imodintro
    iframe Hw
    iright
    iframe He
    try iexists nm
    try iframe Hw
    iexact Hix
  · iexfalso
    icombine Hw Hp gives %Hc
    obtain ⟨-, h⟩ := Hc
    exact absurd h (by simp)

/-- **The published slot refutes the link's boot part.** -/
theorem srvLink_B_pub (γ : SrvRaft) (γw : GName) (nm : SrvLate) :
    latePub (GF := GF) γw nm ∗ (srvLink γ γw).B ⊢ iprop(False) := by
  show dghostVar (GF := GF) γw DFrac.discard (some nm) ∗
      dghostVar γw (DFrac.own (1 : Qp).half) (none : Option SrvLate) ⊢ iprop(False)
  iintro ⟨Hp, HB⟩
  icombine Hp HB gives %Hc
  obtain ⟨-, h⟩ := Hc
  exact absurd h (by simp)

/-- (d6 §13.10.4's law, step 4) **Reading the published link**: with the slot published at `nm`, the link at
the state `s` is its live part at `nm`, the mirror linked at `s`; the way back takes the mirror linked at any
state. -/
theorem srvLink_open (γ0 : ApplyNames) (γ : SrvRaft) (γw : GName) (nm : SrvLate) (s : ApplyState) :
    latePub (GF := GF) γw nm ∗ consLk γ0 (srvLink γ γw) s ⊢
      ixLinkAt γ nm s ∗ ∀ s' : ApplyState, ixLinkAt γ nm s' -∗ consLk γ0 (srvLink γ γw) s' := by
  show dghostVar (GF := GF) γw DFrac.discard (some nm) ∗
      (dghostVar γw (DFrac.own (1 : Qp).half) (none : Option SrvLate) ∨
        (bootEnded γ0 ∗ ∃ nm' : SrvLate, dghostVar γw DFrac.discard (some nm') ∗ ixLinkAt γ nm' s)) ⊢
      ixLinkAt γ nm s ∗ ∀ s' : ApplyState, ixLinkAt γ nm s' -∗
        (dghostVar γw (DFrac.own (1 : Qp).half) (none : Option SrvLate) ∨
          (bootEnded γ0 ∗ ∃ nm' : SrvLate, dghostVar γw DFrac.discard (some nm') ∗ ixLinkAt γ nm' s'))
  iintro ⟨#Hp, HL⟩
  icases HL with (HB | ⟨#He, %nm', #Hp', Hix⟩)
  · iexfalso
    icombine Hp HB gives %Hc
    obtain ⟨-, h⟩ := Hc
    exact absurd h (by simp)
  · icombine Hp Hp' gives %Hc
    obtain ⟨-, h⟩ := Hc
    cases h
    iframe Hix
    iintro %s' Hix'
    iright
    iframe He
    iexists nm
    iframe Hp Hix'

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

end defs

end EtcdGrove
end Perennial
