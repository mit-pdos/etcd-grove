/-
**A `*timeoutConn` and what it holds** (`client/pkg/transport/timeout_conn.go`), for the contract of a connection
(`Proof/net/ListenerOk.lean`): `isTimeoutConn` (persistent) is a `timeoutConn` over a connection that has the contract, and
`tcD`, `tcS`, `tcRd` are its own `D`, `S` and `Rd`.

`mu` guards `readErr`, the error of the last failed `Read`, returned again until the read deadline is set. With no read timeout
(`readTimeout <= 0`) `Read` uses neither, and `D`, `S` and `Rd` are the wrapped connection's. With one, `Read` sets the wrapped
connection's read deadline itself, so the right to do that is in the lock, and `D` and `S` count the calls of the wrapper's own
`SetReadDeadline` and `SetDeadline`. If that fails, `Read` returns the error and does not keep it. No later `Read` returns a byte all
the same, because the wrapped connection is one whose read deadline fails only for good (`connDeadlineFinal`).
-/
module

public import Proof.go_etcd_io.etcd.client.pkg.v3.transport.ListenerBase
public import Perennial.Proof.sync
public import Perennial.Ghost.GhostVar
public import Perennial.Ghost.MonoNat

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.etcd.client.pkg.v3

/-- A reader's state as a ghost variable's value. -/
instance RdSt.countable : Pos.Countable RdSt :=
  .ofInjective (fun st => Pos.Countable.encode (match st with
    | .live => (none : Option (Option Nat))
    | .ended => some none
    | .failed k => some (some k))) (by
    intro a b h
    have h := Pos.encode_inj h
    cases a <;> cases b <;> simp_all)

/-- The ghost names of a `timeoutConn` with a read timeout. -/
structure transport.TcNames where
  /-- the calls of its `SetReadDeadline` and `SetDeadline` -/
  cnt : GName
  /-- how its last failed `Read` left the reader -/
  last : GName

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS]

/-- `readErr`'s value `err`, after `m` calls of `SetReadDeadline` and `SetDeadline`, the last failure `g`: `nil`, and they were called
since the failure; or the failure's error. (After `io.EOF` they clear it, and the wrapped connection returns it again.) -/
def transport.readErrOk (m : Nat) (g : RdSt) (err : GoInterface) : IProp GF :=
  iprop((⌜err = interface.nil ∧ ∀ j, g = .failed j → j < m⌝) ∨
    (⌜g = .failed m ∨ g = .ended⌝ ∗ connErrOk err) ∨ (⌜g = .ended⌝ ∗ connEOF err))

instance transport.readErrOk_persistent (m : Nat) (g : RdSt) (err : GoInterface) :
    Persistent (transport.readErrOk (GF := GF) m g err) := by
  unfold transport.readErrOk; infer_instance

/-- What the lock `mu` holds. -/
def transport.tcLock (γ : transport.TcNames) (c : Loc) (rt : w64) (D : Nat → IProp GF) : IProp GF :=
  iprop(∃ err : GoInterface, c.[transport.timeoutConn, go!"readErr"] ↦ err ∗
    (⌜sint.Z rt ≤ 0⌝ ∨ ∃ (m n : Nat) (g : RdSt), D n ∗ monoNatAuthOwn γ.cnt (1 : Qp).half m ∗
      ghostVar γ.last (1 : Qp).half g ∗ transport.readErrOk m g err))

/-- **`c` is a `timeoutConn` over the connection `ii`** (persistent), which has the contract and is
`connDeadlineFinal`. -/
def transport.isTimeoutConn (γ : transport.TcNames) (c : Loc) (ii : GoInterfaceOk) (wt rt : w64) (cn : Nat) (P Q : Proto GF)
    (D S : Nat → IProp GF) (Rd : RdSt → List w8 → IProp GF) : IProp GF :=
  iprop(c.[transport.timeoutConn, go!"Conn"] ↦□ GoInterface.ok ii ∗ c.[transport.timeoutConn, go!"writeTimeout"] ↦□ wt ∗
    c.[transport.timeoutConn, go!"readTimeout"] ↦□ rt ∗ connMethodsOk ii cn P Q D S Rd ∗ connDeadlineFinal ii D Rd ∗
    monoNatLbOwn γ.cnt 0 ∗
    ∃ γm, sync.isMutex γm (c.[transport.timeoutConn, go!"mu"]) (transport.tcLock γ c rt D))

instance transport.isTimeoutConn_persistent (γ : transport.TcNames) (c : Loc) (ii : GoInterfaceOk) (wt rt : w64) (cn : Nat)
    (P Q : Proto GF) (D S : Nat → IProp GF) (Rd : RdSt → List w8 → IProp GF) :
    Persistent (transport.isTimeoutConn γ c ii wt rt cn P Q D S Rd) := by
  unfold transport.isTimeoutConn; infer_instance

/-- The right to set its read deadline, set `k` times. -/
def transport.tcD (γ : transport.TcNames) (rt : w64) (D : Nat → IProp GF) (k : Nat) : IProp GF :=
  if sint.Z rt ≤ 0 then D k else monoNatAuthOwn γ.cnt (1 : Qp).half k

/-- Its read deadline was set at least `k` times. -/
def transport.tcS (γ : transport.TcNames) (rt : w64) (S : Nat → IProp GF) (k : Nat) : IProp GF :=
  if sint.Z rt ≤ 0 then S k else monoNatLbOwn γ.cnt k

/-- With a read timeout, its reader's state `st` when the last failure kept in `readErr` is `last` and the wrapped connection's reader's
state `st'`: a failure not kept (`startRead`'s) ended the wrapped connection. -/
def transport.tcRel (st last st' : RdSt) : Prop :=
  (last = .ended → st = .ended) ∧ (st = .ended → st' = .ended) ∧ (∀ j, st = .failed j → last = .failed j ∨ st' = .ended)

/-- Its reader's state. -/
def transport.tcRd (γ : transport.TcNames) (rt : w64) (Rd : RdSt → List w8 → IProp GF) (st : RdSt) (R : List w8) : IProp GF :=
  if sint.Z rt ≤ 0 then Rd st R else
    iprop(∃ g st' : RdSt, ghostVar γ.last (1 : Qp).half g ∗ Rd st' R ∗ ⌜transport.tcRel st g st'⌝)

/-- What `startRead` gives when it returns `nil`: the reader's state, and, after a failure, unless the wrapped connection ended,
the wrapper's read deadline was set since. -/
def transport.tcReady (γ : transport.TcNames) (Rd : RdSt → List w8 → IProp GF) (st : RdSt) (R : List w8) : IProp GF :=
  iprop(∃ g st' : RdSt, ghostVar γ.last (1 : Qp).half g ∗ Rd st' R ∗ ⌜transport.tcRel st g st'⌝ ∗
    ∀ j, ⌜st = .failed j ∧ st' ≠ .ended⌝ → monoNatLbOwn γ.cnt (j + 1))

/-! ### Laws -/

/-- A count as two halves, both ways. -/
theorem transport.cnt_halves (γ : GName) (q : Qp) (k : Nat) :
    (monoNatAuthOwn γ q k : IProp GF) ⊣⊢ monoNatAuthOwn γ q.half k ∗ monoNatAuthOwn γ q.half k := by
  conv => lhs; rw [← Qp.half_add_half q]
  exact (monoNatAuthOwn_fractional γ k).fractional _ _

theorem transport.tc_rdlLaws (γ : transport.TcNames) (rt : w64) (D S : Nat → IProp GF) :
    rdlLaws D S ∗ monoNatLbOwn γ.cnt 0 ⊢ rdlLaws (transport.tcD γ rt D) (transport.tcS γ rt S) := by
  by_cases h : sint.Z rt ≤ 0
  · have e1 : transport.tcD γ rt D = D := by funext k; simp [transport.tcD, h]
    have e2 : transport.tcS γ rt S = S := by funext k; simp [transport.tcS, h]
    rw [e1, e2]
    iintro ⟨#H, -⟩
    iexact H
  · have e1 : transport.tcD γ rt D = fun k => monoNatAuthOwn γ.cnt (1 : Qp).half k := by funext k; simp [transport.tcD, h]
    have e2 : transport.tcS γ rt S = fun k => monoNatLbOwn γ.cnt k := by funext k; simp [transport.tcS, h]
    rw [e1, e2]
    unfold rdlLaws
    iintro ⟨-, #H0⟩
    isplit
    · iintro !> %k H
      ihave #Hl := monoNatLbOwn_get _ _ _ $$ H
      iframe H Hl
    isplit
    · iintro !> %k %j H #Hl
      icases monoNatLbOwn_valid _ _ _ _ $$ H Hl with %hv
      ipureintro; exact hv.2
    isplit
    · iintro !> %k #H !>
      iexact H
    · iintro !>
      iexact H0

theorem transport.tc_connReadLaw (γ : transport.TcNames) (rt : w64) (cn : Nat) (P : Proto GF)
    (Rd : RdSt → List w8 → IProp GF) :
    connReadLaw cn P Rd ⊢ connReadLaw cn P (transport.tcRd γ rt Rd) := by
  by_cases h : sint.Z rt ≤ 0
  · have e : transport.tcRd γ rt Rd = Rd := by funext st R; simp [transport.tcRd, h]
    rw [e]
  · unfold connReadLaw transport.tcRd
    simp only [h, ↓reduceIte]
    iintro #H !> %st %R ⟨%g, %st', Hg, HR, %hg⟩
    icases H $$ HR with ⟨HR, HP, HL⟩
    iframe HP HL
    iexists g, st'
    iframe Hg HR
    ipureintro; exact hg

/-- **A new `timeoutConn`** over a connection that has the contract and is `connDeadlineFinal`, nothing read of it. -/
theorem transport.isTimeoutConn_new [sync.Assumptions] (c : Loc) (ii : GoInterfaceOk) (wt rt : w64) (cn : Nat) (P Q : Proto GF)
    (D S : Nat → IProp GF) (Rd : RdSt → List w8 → IProp GF) :
    c ↦ ({ Conn' := GoInterface.ok ii, writeTimeout' := wt, readTimeout' := rt, mu' := zero_val sync.Mutex,
           readErr' := interface.nil } : transport.timeoutConn) ∗
      connMethodsOk ii cn P Q D S Rd ∗ connDeadlineFinal ii D Rd ∗ D 0 ∗ Rd .live [] ⊢
      |={⊤}=> ∃ γ, transport.isTimeoutConn γ c ii wt rt cn P Q D S Rd ∗ transport.tcD γ rt D 0 ∗
        transport.tcRd γ rt Rd .live [] := by
  iintro ⟨Hc, #Hm, #Hf, HD, HRd⟩
  iStructNamed Hc
  ipersist Conn
  ipersist writeTimeout
  ipersist readTimeout
  imod mono_nat_own_alloc (GF := GF) 0 with ⟨%γc, Hcnt, #H0⟩
  imod ghostVar_alloc (GF := GF) RdSt.live with ⟨%γl, Hl⟩
  icases (ghostVar_split_half γl 1 RdSt.live).1 $$ Hl with ⟨Hl1, Hl2⟩
  icases (transport.cnt_halves γc 1 0).1 $$ Hcnt with ⟨Hc1, Hc2⟩
  by_cases h : sint.Z rt ≤ 0
  · imod sync.init_Mutex (transport.tcLock ⟨γc, γl⟩ c rt D) ⊤ _ $$ mu [readErr] with ⟨%γm, #Hmu⟩
    · inext; unfold transport.tcLock
      iexists interface.nil
      iframe readErr
      ileft; ipureintro; exact h
    imodintro
    iexists ⟨γc, γl⟩
    unfold transport.isTimeoutConn transport.tcD transport.tcRd
    simp only [h, ↓reduceIte]
    iframe HD HRd Conn writeTimeout readTimeout Hm Hf H0
    iexists γm; iexact Hmu
  · imod sync.init_Mutex (transport.tcLock ⟨γc, γl⟩ c rt D) ⊤ _ $$ mu [readErr HD Hc1 Hl1] with ⟨%γm, #Hmu⟩
    · inext; unfold transport.tcLock
      iexists interface.nil
      iframe readErr
      iright
      iexists 0, 0, RdSt.live
      iframe HD Hc1 Hl1
      unfold transport.readErrOk
      ileft; ipureintro
      exact ⟨rfl, fun j hj => by cases hj⟩
    imodintro
    iexists ⟨γc, γl⟩
    unfold transport.isTimeoutConn transport.tcD transport.tcRd
    simp only [h, ↓reduceIte]
    iframe Hc2 Conn writeTimeout readTimeout Hm Hf H0
    isplitr
    · iexists γm; iexact Hmu
    iexists RdSt.live, RdSt.live
    iframe Hl2 HRd
    ipureintro
    exact ⟨fun h => h, fun h => h, fun j h => by cases h⟩

/-- **The step of `SetReadDeadline` and `SetDeadline`**, from the lock's state, with a read timeout: `readErr` is `nil`, the
wrapped connection's deadline was set. -/
theorem transport.tc_set (γ : transport.TcNames) (m k n : Nat) (g : RdSt) (err : GoInterface) (D : Nat → IProp GF) :
    monoNatAuthOwn γ.cnt (1 : Qp).half k ∗ D n ∗ monoNatAuthOwn γ.cnt (1 : Qp).half m ∗
      ghostVar γ.last (1 : Qp).half g ∗ transport.readErrOk m g err ⊢
      |={⊤}=> monoNatAuthOwn γ.cnt (1 : Qp).half (k + 1) ∗ ∃ (m n : Nat) (g : RdSt), D n ∗
        monoNatAuthOwn γ.cnt (1 : Qp).half m ∗ ghostVar γ.last (1 : Qp).half g ∗
        transport.readErrOk m g interface.nil := by
  iintro ⟨H1, HD, H2, Hg, #He⟩
  icases monoNatAuthOwn_agree _ _ _ _ _ $$ H1 H2 with %hk
  obtain ⟨-, rfl⟩ := hk
  ihave H := (transport.cnt_halves γ.cnt 1 k).2 $$ [$H1 $H2]
  imod mono_nat_own_update (GF := GF) (k + 1) (Nat.le_succ k) $$ H with ⟨H, -⟩
  icases (transport.cnt_halves γ.cnt 1 (k + 1)).1 $$ H with ⟨H1, H2⟩
  ihave %hg : ⌜∀ j, g = .failed j → j < k + 1⌝ $$ []
  · iunfold transport.readErrOk at He
    icases He with (%h | ⟨%h, -⟩ | ⟨%h, -⟩)
    · ipureintro; exact fun j hj => Nat.lt_succ_of_lt (h.2 j hj)
    · ipureintro; intro j hj
      rcases h with h | h <;> rw [h] at hj <;> cases hj
      exact Nat.lt_succ_self _
    · ipureintro; intro j hj; rw [h] at hj; cases hj
  imodintro
  iframe H1
  iexists k + 1, n, g
  iframe HD H2 Hg
  unfold transport.readErrOk
  ileft; ipureintro; exact ⟨rfl, hg⟩

end defs

end EtcdGrove
end Perennial
