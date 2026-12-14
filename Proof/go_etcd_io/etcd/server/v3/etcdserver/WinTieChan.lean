/-
**The server's ghost channel through a write's commit** (d6 round (B) B2, item 1; `notes/etcd-dist-d6.md` §13.14.2, the
ledger entry "d6 a5 P1 (envAus argument)"): `srvChan γA γw`, the `apply.KChan` the server will instantiate the apply
package's specs at in place of `apply.KChan.triv`: its input the apply thread's half of the protocol's state with the
entry in flight, its output that half back with, after a non-empty commit, the bump witness (`bumpWit`). And
`envAus_tie_link`, the store's builders at the environment at that channel and at the apply thread's eighth of the
mirror (`E.stq = ⅛`), the end builder `au_end_tie_link` (`WinTieLink.lean`). Lean-first; reached by no axiom. Used by
nothing yet: the server's wiring (part 1, `stq` ⅛, the closes, gap (ii)) is the rest of B2 (§13.14.2).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.WinTieApply
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.WinTieLink

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section
namespace Perennial
namespace EtcdGrove
namespace srvApi
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.mvcc mvcc.api
open go_etcd_io.etcd.server.v3.lease (LeaseItem)
open lease (LWin)

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- (d6 a5 P1, round 2's text) **The server's channel**: the end builder takes the apply thread's half of the
protocol's state (`γA.st`'s half only, zeldovich-4 option (a), E 7689833416: the `cur` share stays with the caller, framed
around the transaction) with the entry in flight (`pending = true`, what the bump needs: `au_end_tie_link`) and gives it
back with, after a non-empty commit, the bump witness (what the entry's close `lkStep_srvLink_doneBumped` takes). -/
def srvChan (γA : ApplyNames) (γw : GName) : apply.KChan GF :=
  ⟨ApplyState, fun s => iprop(ghostVar γA.st (1 : Qp).half s ∗ ⌜s.pending = true⌝ ∗ unbumpWit γw),
   fun pend s => iprop(ghostVar γA.st (1 : Qp).half s ∗ ((⌜pend = []⌝ ∗ unbumpWit γw) ∨ bumpWit γw)), false⟩

end defs

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- I-L. Build the channel for any link exposing the published
mirror during an entry, with a way to restore the same apply state. -/
theorem envAus_tie_link_at (Hp : persistent.law (GF := GF)) (Hr : mvccState_reachable.law (GF := GF))
    (E : apply.AEnv GF) (Fr : Prop) (hq : E.stq = (1 : Qp).half.half.half)
    [hNxP : ∀ l, Persistent (E.Nx l)] [hNxT : ∀ l, Timeless (E.Nx l)]
    [hCpP : ∀ c, Persistent (E.Cp c)] [hCpT : ∀ c, Timeless (E.Cp c)]
    (γA : ApplyNames) (Rw : TRow GF) (γr : SrvRaft) (γw : GName) (nm : SrvLate) (hnm : nm.γs = E.γs)
    (hT : E.NxT = srvNxT γr γw) (Lk : TLink GF)
    (hAt : ∀ s : ApplyState, s.pending = true →
      latePub (GF := GF) γw nm ∗ consInv γA Rw Lk ∗ ghostVar γA.st (1 : Qp).half s ⊢
        ghostVar γA.st (1 : Qp).half s ∗ ixLinkAt γr nm s ∗ (ixLinkAt γr nm s -∗ consInv γA Rw Lk)) :
    kvStoreInvG (GF := GF) E.kv E.γ E.Nx E.Cp E.γs ∗ winTieRes E Fr ∗
      inv applyN (consInv γA Rw Lk) ∗ latePub γw nm ⊢ apply.envAus E (srvChan γA γw) := by
  haveI := kvStoreInvG_persistent Hp E.kv E.γ E.Nx E.Cp E.γs
  iintro ⟨#Hk, #Ht, #HiA, #Hpub⟩
  iunfold winTieRes at Ht
  icases Ht with ⟨%γt, %HWt, #Hti, -⟩
  iunfold apply.envAus
  rw [hq, HWt, hT]
  isplitr
  · iintro !> %log %c %X Hw HX
    iapply (au_begin E.Nx E.Cp Hp E.kv E.γ E.γs log c X) $$ Hk Hw HX
  isplitr
  · iintro !> %log %c %X Hw HX
    iapply (au_wread E.Nx E.Cp Hp E.kv E.γ E.γs log c X) $$ Hk Hw HX
  isplitr
  · -- the server's channel: the apply thread's half at `pending = true` in, back with the bump witness
    iintro !> %log %c %pend %w %x Hw Hwt HI Hnx Hnt %HT #Hwit
    iunfold srvChan at HI
    icases HI with ⟨HsA, %Hpd, Hu⟩
    ihave #Hnt' : iprop(□ (⌜pend ≠ []⌝ -∗ srvNxT (GF := GF) γr γw (mvcc.commitLog log pend))) $$ [Hnt]
    · by_cases hpe : pend = []
      · iclear Hnt
        imodintro
        iintro %hne
        exact absurd hpe hne
      · ihave #Hn := Hnt $$ %hpe
        imodintro
        iintro -
        iexact Hn
    rw [show (srvChan (GF := GF) γA γw).O pend x = iprop(ghostVar (A := ApplyState) γA.st (1 : Qp).half x ∗ ((⌜pend = []⌝ ∗ unbumpWit γw) ∨ bumpWit γw)) from rfl]
    iapply (au_end_tie_link_atS E.Nx E.Cp Hp E.kv E.γ E.γs Fr (mvccLeases E.γ) γt γA Rw γr γw nm hnm x Hpd log c pend w
      Lk (hAt x Hpd))
      $$ Hk Hti HiA Hpub Hw Hwt Hnx Hnt' [] Hwit HsA Hu
    · ipureintro; exact HT
  isplitr
  · iintro !> %log %c %rev %hrev Hw Hc Hcp
    ihave H := (au_compact E.Nx E.Cp Hp E.kv E.γ E.γs log c rev hrev) $$ Hk Hw Hc Hcp
    iExactEq H; rfl
  isplitr
  · iintro !> %log %c Hw
    imod (writer_facts E.Nx E.Cp Hp Hr E.kv E.γ E.γs log c) $$ Hk Hw with ⟨Hw, #Hlb, #Hnx, Hrc, %Hre⟩
    imodintro
    iframe Hw Hlb Hrc
    isplitr
    · imodintro; iexact Hnx
    ipureintro; exact Hre
  iintro !> %log %c %F Hw HF
  iapply (writer_floor E.Nx E.Cp Hp E.kv E.γ E.γs log c F) $$ Hk Hw HF

/-- **The store's builders at the environment, with the tie and the server's link** (d6 round (B) B2): at the apply
thread's eighth `E.stq = ⅛`, the share-generic builders of the store invariant, and the end builder from
`au_end_tie_link` at the server's channel: the protocol invariant at the server's link, the late slot published at
names whose mirror is the store's, and the server's entry target witness (`E.NxT = srvNxT γr γw`). -/
theorem envAus_tie_link (Hp : persistent.law (GF := GF)) (Hr : mvccState_reachable.law (GF := GF))
    (E : apply.AEnv GF) (Fr : Prop) (hq : E.stq = (1 : Qp).half.half.half)
    [hNxP : ∀ l, Persistent (E.Nx l)] [hNxT : ∀ l, Timeless (E.Nx l)]
    [hCpP : ∀ c, Persistent (E.Cp c)] [hCpT : ∀ c, Timeless (E.Cp c)]
    (γA : ApplyNames) (Rw : TRow GF) (γr : SrvRaft) (γw : GName) (nm : SrvLate) (hnm : nm.γs = E.γs)
    (hT : E.NxT = srvNxT γr γw) :
    kvStoreInvG (GF := GF) E.kv E.γ E.Nx E.Cp E.γs ∗ winTieRes E Fr ∗
      inv applyN (consInv γA Rw (srvLink γr γw)) ∗ latePub γw nm ⊢ apply.envAus E (srvChan γA γw) := by
  exact envAus_tie_link_at Hp Hr E Fr hq γA Rw γr γw nm hnm hT (srvLink γr γw)
    (consInv_srvLink_at γA Rw γr γw nm)

end laws

end srvApi
end EtcdGrove
end Perennial
