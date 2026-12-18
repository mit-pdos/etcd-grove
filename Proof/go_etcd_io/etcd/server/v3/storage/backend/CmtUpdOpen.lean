/-
Lean-first (no Rocq counterpart). I-L, I-B. **A credit-free update of the client's payload inside the crash-mode commit
invariant while the backend is open**, over the commit invariant with the private row (`cmtInvLastR`, `cmtBodyLast`;
codex-1 b94edaa9920), at every lock resource `Pr` and hook certificate `Hk` (ledger 2026-12-13, "the opener's first
concrete call"). `notCrashed` refutes the crashed side, `bOpen γ q` the stopped side; the running record's payload
`KB Dl Dc` (timeless) is updated with zero later credits, and the committed data `Dc`, the private `Last Dc`, the
record, the readers' bound and the registrations stay as they are. This is `Finalize`'s stage bump's update
(data-r5's `cmtInvKc_upd_KB_open`, which opened the pre-`Last` `cmtBodyK`); the born store's `Finalize` uses it.
Defs tier.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvBackend

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace backend

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- I-L, I-B. **The credit-free payload update inside `cmtInvKcH` while the backend is open** (any held resource
`Pkh`, lock resource `Pr`, certificate `Hk`): the update `hupd` runs at the running record's `(Dl, Dc)`; `Last Dc` is
framed, so the private row seeded at the open survives. -/
theorem cmtInvKcH_updKB_open (γ : BNames) (P : BParams) (W Pk Pkh : IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (_i0 : Fs.Ino) (KB : Data → Data → IProp GF) [∀ Dl Dn, Timeless (KB Dl Dn)]
    (IC : Data → Data → IProp GF) (Out : Data → IProp GF) (gic gout γt : GName) (Hk : Data → IProp GF)
    (q : Qp) (E : CoPset) (hE : (↑cmtN : CoPset) ⊆ E) (R Q : IProp GF)
    (hupd : ∀ Dl Dn : Data, ⊢ KB Dl Dn -∗ R ={E \ ↑cmtN}=∗ KB Dl Dn ∗ Q) :
    ⊢ cmtInvKcH γ P W Pk Pkh Pr KB IC Out gic gout γt Hk -∗
      bOpen γ q -∗ notCrashed -∗ R ={E}=∗ bOpen γ q ∗ notCrashed ∗ Q := by
  iintro #Hci Ho Hnc HR
  iunfold cmtInvKcH at Hci
  icases Hci with ⟨-, -, -, -, -, -, #HlastInv⟩
  iunfold cmtInvLastR at HlastInv
  icases HlastInv with ⟨%Last, %htLast, -, #Hinv⟩
  imod inv_acc hE $$ Hinv with ⟨Hb, Hclose⟩
  imod notCrashed_or_crashed $$ [$Hnc $Hb] with ⟨Hnc, Hb⟩
  iunfold cmtBodyLast at Hb
  icases Hb with (⟨%Dc, %Dl, %io, Hq, Hk, >HK, Hlast, Hfk, Hregs, Hct⟩ | Hsw | ⟨>#Hst, -⟩)
  rotate_left
  · -- (#92 landing 2b-3 stage 2) the swapping case: the payload updated in place
    ihave Hsw := later_mono (cmtSwapL_kb γ P W Pk KB Last) $$ Hsw
    icases Hsw with ⟨%Dl, %Dc, >HK, Hback⟩
    imod hupd Dl Dc $$ HK HR with ⟨HK, HQ⟩
    imod Hclose $$ [Hback HK] with -
    · inext
      ileft
      iunfold cmtBodyLast
      iright; ileft
      iapply Hback $$ %KB HK
    imodintro
    iframe Ho Hnc HQ
  · iunfold bOpen at Ho
    icases Ho with ⟨Hopn, -⟩
    iunfold bStopped at Hst
    icombine Hopn Hst gives %hcb
    exact absurd hcb.2 (by decide)
  imod hupd Dl Dc $$ HK HR with ⟨HK, HQ⟩
  imod Hclose $$ [Hq Hk HK Hlast Hfk Hregs Hct] with -
  · inext
    ileft
    iunfold cmtBodyLast
    ileft
    iexists Dc, Dl, io
    iframe Hq
    iframe Hk HK Hlast Hfk Hregs Hct
  imodintro
  iframe Ho Hnc HQ

/-- I-L, I-B. `cmtInvKcH_updKB_open` at the lock's own resource (`cmtInvKc … Hk Pr`, what the open's post holds). -/
theorem cmtInvKc_updKB_open (γ : BNames) (P : BParams) (W Pk : IProp GF) (i0 : Fs.Ino)
    (KB : Data → Data → IProp GF) [∀ Dl Dn, Timeless (KB Dl Dn)]
    (IC : Data → Data → IProp GF) (Out : Data → IProp GF) (gic gout γt : GName)
    (Hk : Data → IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (q : Qp) (E : CoPset) (hE : (↑cmtN : CoPset) ⊆ E) (R Q : IProp GF)
    (hupd : ∀ Dl Dn : Data, ⊢ KB Dl Dn -∗ R ={E \ ↑cmtN}=∗ KB Dl Dn ∗ Q) :
    ⊢ cmtInvKc γ P W Pk KB IC Out gic gout γt Hk Pr -∗
      bOpen γ q -∗ notCrashed -∗ R ={E}=∗ bOpen γ q ∗ notCrashed ∗ Q := by
  iintro #Hci
  iapply cmtInvKcH_updKB_open γ P W Pk Pk Pr i0 KB IC Out gic gout γt Hk q E hE R Q hupd
  iunfold cmtInvKc at Hci
  iunfold cmtInvKcH
  iexact Hci

end proof

end backend
end EtcdGrove
end Perennial
