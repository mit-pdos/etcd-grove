module

public import Proof.go_etcd_io.raft.v3.Protocol.Enter

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.raft.v3

section
variable [GooseExts]
variable {GF : BundledGFunctors} [AllG GF]


/-- I-R. A positive term has entered this member's campaign map, possibly
as a closed key. Either value excludes the initial durable state. -/
def enteredPositive (γ : RaftNames) (id : w64) : IProp GF :=
  iprop(∃ (t : w64) (x : List EntryM × w64), ⌜0 < uint.Z t⌝ ∗ campFrag γ id t x)

instance enteredPositive_persistent (γ : RaftNames) (id : w64) :
    Persistent (enteredPositive (GF := GF) γ id) := by
  unfold enteredPositive
  infer_instance

instance enteredPositive_timeless (γ : RaftNames) (id : w64) :
    Timeless (enteredPositive (GF := GF) γ id) := by
  unfold enteredPositive
  infer_instance

/-- I-R. A populated positive key suffices, even when its value is the closing marker. -/
theorem enteredPositive_of_durFrags (γ : RaftNames) (id : w64) (W : DurMaps) (t : w64) :
    0 < uint.Z t → (W.camps !! t).isSome →
    ⊢ durFrags (GF := GF) γ id W -∗ enteredPositive γ id := by
  intro Ht Hs
  obtain ⟨x, Hx⟩ := Option.isSome_iff_exists.mp Hs
  unfold durFrags
  iintro ⟨-, -, #Hc, -⟩
  unfold enteredPositive
  iexists t, x
  isplitr
  · ipureintro; exact Ht
  iapply (BigSepM.bigSepM_lookup (Φ := fun (T : w64) (y : List EntryM × w64) =>
    campFrag (GF := GF) γ id T y) Hx) $$ Hc

/-- I-R. Use the precise maps at the cut. Their fragments become available at enter. -/
theorem enteredPositive_of_cutClose (γ : RaftNames) (id : w64) (V : DurMaps) (πc : List Prom) (t : w64) :
    0 < uint.Z t →
    ⊢ durFrags (GF := GF) γ id (virt V (cutClose V πc t)) -∗
      enteredPositive γ id := by
  intro Ht
  exact enteredPositive_of_durFrags γ id (virt V (cutClose V πc t)) t Ht (cutClose_set V πc t)

/-- I-R. The leader fast path supplies a campaign record without using the new batch. -/
theorem enteredPositive_of_isLeader (γ : RaftNames) (id term : w64) :
    γ.reBoot ≠ [] →
    ⊢ isLeader (GF := GF) γ id term -∗ enteredPositive γ id := by
  intro Hboot
  unfold isLeader isWin isWinCore
  iintro ⟨%q, %c, ⟨%γw, %F0, %k, %M, -, #HcK, -, -, -⟩, -⟩
  ihave #Hcopy := HcK
  iunfold isCampK at Hcopy
  icases Hcopy with ⟨%γc, %H, -⟩
  unfold enteredPositive
  iexists term, (F0, k)
  isplitr
  · ipureintro
    exact Int.lt_of_lt_of_le (by decide : (0 : Int) < 2) (H.2.2.2.2 Hboot)
  unfold campFrag
  ileft
  iexact HcK

/-- I-R. A campaign record or closed key belongs to the member's entered map. -/
theorem campFrag_entered_key (γ : RaftNames) (id t : w64) (x : List EntryM × w64)
    (E : DurMaps) (q : Qp) :
    ⊢ durShares (GF := GF) γ id q E -∗ campFrag γ id t x -∗
      ⌜(E.camps !! t).isSome⌝ := by
  unfold durShares campFrag
  iintro ⟨%γv, %γa, %γc, %γl, %γe, %Hnames, -, -, Hc, -, -⟩ (#Hf | ⟨-, #Hf⟩)
  · iunfold isCampK at Hf
    icases Hf with ⟨%γc', %Hn, #He, -⟩
    have he := Hn.1
    rw [Hnames.2.2.1] at he
    cases he
    ihave %Hl := ghost_map_lookup $$ Hc He
    ipureintro; rw [Hl]; rfl
  · iunfold isCampNone at Hf
    icases Hf with ⟨%γc', %Hn, #He⟩
    rw [Hnames.2.2.1] at Hn
    cases Hn
    ihave %Hl := ghost_map_lookup $$ Hc He
    ipureintro; rw [Hl]; rfl

variable [ReceiptGS GF] [InvGS GF]

/-- I-R. The member's durable term bounds every entered campaign key, even closed keys. -/
theorem ownDurGhost_campFrag_term (γ : RaftNames) (id t : w64) (x : List EntryM × w64) (S : RaftState) :
    ⊢ ownDurGhost (GF := GF) γ id S -∗ campFrag γ id t x -∗ ⌜uint.Z t ≤ uint.Z S.term⌝ := by
  unfold ownDurGhost
  iintro ⟨%E, Hsh, #Hd, -⟩ #Hf
  ihave %Hkey := campFrag_entered_key γ id t x E _ $$ Hsh Hf
  iunfold durPers at Hd
  icases Hd with ⟨%kd, %fp, %Hp, -⟩
  ipureintro; exact Hp.2.2.1 t Hkey

/-- I-R. A snapshot for a member that has already entered a positive term contradicts
that member's initial durable state, including across a crash and rearm. -/
theorem ownDurGhost_init_no_enteredPositive (γ : RaftNames) (id : w64) :
    ⊢ ownDurGhost (GF := GF) γ id RaftState.init -∗
      enteredPositive γ id -∗ ⌜False⌝ := by
  unfold enteredPositive
  iintro Hdur ⟨%t, %x, %Hpos, #Hf⟩
  ihave %Hle := ownDurGhost_campFrag_term γ id t x RaftState.init $$ Hdur Hf
  have hzero : uint.Z RaftState.init.term = 0 := rfl
  ipureintro
  exact (Int.not_lt_of_ge (hzero ▸ Hle : uint.Z t ≤ 0)) Hpos

variable [CrashGS GF] in
/-- I-R. A crash cut with pending promises regains the ordinary durable state
at the actual vacant slot, before rearm. -/
theorem ownDurGhostR_init_no_enteredPositive (E : CoPset) (γ : RaftNames) (id : w64)
    (HE : ↑(raftN γ) ⊆ E) :
    ⊢ raftIdSlot (GF := GF) γ id -∗ ownDurGhostR γ id RaftState.init -∗
      enteredPositive γ id ={E}=∗ ⌜False⌝ := by
  iintro Hslot Hdur Hw
  imod raft_vacant_mint E γ id RaftState.init HE $$ Hslot Hdur with ⟨-, Hdur⟩
  imodintro
  iapply ownDurGhost_init_no_enteredPositive γ id $$ Hdur Hw

end

end EtcdGrove
end Perennial
