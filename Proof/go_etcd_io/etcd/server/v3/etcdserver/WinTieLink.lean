/-
**The tie's builders with the server's link** (d6 round 2, a5 part 2; `notes/etcd-dist-d6.md` §13.12.13): `au_end_tie`
at the apply thread's eighth of the KV mirror (`wStQ γs ⅛`, the `stq` ¼ → ⅛ of the ledger entry "d6 a5: `stq` ¼ → ⅛"),
the freed eighth the server's link's (`ixLinkAt`'s, in `consInv … (srvLink γr γw)`). Both of the write's steps update
the mirror `γs.st`, so both open the protocol invariant and move the link's eighth with the others: the notify step
with the pending changes (`ixLinkAt_pend`), the commit step to the committed log, a non-empty commit as the link's bump
to the entry's target (`ixLinkAt_commit`), which needs the entry in flight: the apply thread's half of the protocol's
state at `pending = true` (P1's channel, coordinator-E #84 round 2), which the step gives back with, after a bump, the
bump witness (`bumpWit`: the Finding 4 closure, (a)). Lean-first. Used by nothing yet: the server's wiring (`envAus`'
channel, `isServerCI … (srvLink γ γw)`) is the rest of round 2.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.WinTie
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvLink

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section
namespace Perennial
namespace EtcdGrove
namespace srvApi
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.mvcc mvcc.api
open go_etcd_io.etcd.server.v3.lease (LeaseItem)
open lease (LWin LWinRec lastWin lessorWinTie lessorAt winWit)

/-- The protocol invariant's namespace inside the store's AUs' mask, outside the store invariant's and the tie's. -/
theorem applyN_tieMask : (↑applyN : CoPset) ⊆ ((⊤ \ ↑mvccN) \ ↑kvsN) \ ↑winTieN := by
  intro p hp
  rw [Std.LawfulSet.mem_diff]
  refine ⟨Perennial.mask_ndot_ne2 nroot "apply" "mvcc" "server_kv_store" (by decide) (by decide) p hp, fun h' => ?_⟩
  have h := Perennial.mask_ndot_ne' nroot "apply" "server_lessor_win" (by decide) p hp
  rw [Std.LawfulSet.mem_diff] at h
  exact h.2 h'

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable (Nx : mvcc.Log → IProp GF) (Cp : Int → IProp GF)
variable [hNxP : ∀ l, Persistent (Nx l)] [hNxT : ∀ l, Timeless (Nx l)]
variable [hCpP : ∀ c, Persistent (Cp c)] [hCpT : ∀ c, Timeless (Cp c)]

/-- `au_end_tie_link_at` on the state half alone (zeldovich-4, codex-1 #92 7689827936): the end builder reads and
updates only `ghostVar γA.st (1/2) sA` and `consInv`; the `cur` share is not its concern (`srvChan`, option (a)). -/
theorem au_end_tie_link_atS (Hp : persistent.law (GF := GF)) (kv : GoInterface) (γ : MvccName)
    (γs : KVSNames) (Fr : Prop) (γl : GName) (γt : WTNames) (γA : ApplyNames) (Rw : TRow GF) (γr : SrvRaft)
    (γw : GName) (nm : SrvLate) (hnm : nm.γs = γs) (sA : ApplyState) (hpd : sA.pending = true)
    (log : mvcc.Log) (c : Int) (pend : List mvcc.Change) (w : Option LWin)
    (Lk : TLink GF)
    (hAt : latePub (GF := GF) γw nm ∗ consInv γA Rw Lk ∗ ghostVar γA.st (1 : Qp).half sA ⊢
      ghostVar γA.st (1 : Qp).half sA ∗ ixLinkAt γr nm sA ∗ (ixLinkAt γr nm sA -∗ consInv γA Rw Lk)) :
    kvStoreInvG (GF := GF) kv γ Nx Cp γs ⊢ winTieInv Nx Fr γl γs γt -∗
      inv applyN (consInv γA Rw Lk) -∗ latePub γw nm -∗
      wStQ γs (1 : Qp).half.half.half log c -∗ winTok γt w -∗ Nx (mvcc.commitLog log pend) -∗
      □ (⌜pend ≠ []⌝ -∗ srvNxT γr γw (mvcc.commitLog log pend)) -∗
      ⌜pend ≠ [] → ∀ (s : Nat) (T : GMap LeaseItem w64), w = some (s, T) →
        T = itemsOfLog (mvcc.commitLog log pend)⌝ -∗
      winWit γl w (itemsOfLog (mvcc.commitLog log pend)) -∗ ghostVar γA.st (1 : Qp).half sA -∗ unbumpWit γw -∗
        auEnd γ (stAt log c) pend
          iprop(wStQ γs (1 : Qp).half.half.half (mvcc.commitLog log pend) c ∗ winTok γt w ∗
            ghostVar γA.st (1 : Qp).half sA ∗ ((⌜pend = []⌝ ∗ unbumpWit γw) ∨ bumpWit γw)) := by
  subst hnm
  haveI := fun σ => Hp.2.2.2.2.2.1 γ σ
  haveI := kvStoreInvG_persistent Hp kv γ Nx Cp nm.γs
  iintro #Hk #Ht #HiA #Hpub Hw Hwt #Hnx #Hnt %HT #Hwit Hst1 Hu
  iunfold kvStoreInvG at Hk
  icases Hk with ⟨#Hm, #Hinv⟩
  iunfold winTieInv at Ht
  iunfold winTieBody at Ht
  iunfold wStQ at Hw
  icases Hw with ⟨Hw1, Hw2⟩
  iunfold winTok at Hwt
  iunfold auEnd
  iauintro
  unfold atomic_acc
  have Hdisj := kvsN_mvccN
  have Hdisj2 := winTieN_mask
  have Hdisj3 := applyN_tieMask
  iinv Hinv with ⟨%σ, >Hs, >Hst, >Hcr, >Hsl, >Hnl, >#Hnx1, >#Hnx2, >#Hrc, >#Hco⟩ Hclose
  iinv Ht with ⟨%ws, %tl, %tp, %tw, %anc, >Hwt', >Hgw, >Hts, >Htw, >Han, >#Htf, >#Haf, >%Hok⟩ Hclose'
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ((⊤ \ ↑mvccN) \ ↑kvsN) \ ↑winTieN from
    Std.LawfulSet.empty_subset)
  iintro Hclose2
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists σ
  iframe Hs
  isplit
  · iintro Hs
    imod Hclose2 with -
    imod Hclose' $$ [Hwt' Hgw Hts Htw Han] with -
    · inext
      skip
      iexists ws, tl, tp, tw, anc
      iframe Hwt' Hgw Hts Htw Han Htf Haf
      ipureintro; exact Hok
    imod Hclose $$ [Hs Hst Hcr Hsl Hnl] with -
    · inext
      iexists σ
      iframe Hs Hst Hcr Hsl Hnl Hnx1 Hnx2 Hrc Hco
    imodintro
    iframe Hw1 Hw2 Hwt Hst1 Hu
  · iintro ⟨%Hσ, Hs, #Hrc'⟩
    imod Hclose2 with -
    subst Hσ
    simp only [stAt_log, stAt_crev, stAt_pending, stAt_notifiedLog]
    ihave %Hag := ghostVar_agree nm.γs.st _ _ _ _ $$ Hw1 Hts
    simp only [Prod.mk.injEq] at Hag
    obtain ⟨rfl, rfl⟩ := Hag
    -- the link's eighth, in the protocol invariant
    iinv HiA with HA HcA
    imod HA with HA
    icases hAt $$ [$Hpub $HA $Hst1] with ⟨Hst1, Hix, HbA⟩
    icases ixLinkAt_pend γr nm sA $$ Hix with ⟨%x, Hl, Hlb⟩
    ihave %Hagl := ghostVar_agree nm.γs.st _ _ _ _ $$ Hw1 Hl
    subst x
    ihave Hq8 := (ghostVar_split_half nm.γs.st (1 : Qp).half.half (log, (none : Option (List mvcc.Change)))).2
      $$ [Hw1 Hl]
    · iframe
    ihave Hq := (ghostVar_split_half nm.γs.st (1 : Qp).half (log, (none : Option (List mvcc.Change)))).2
      $$ [Hq8 Hts]
    · iframe
    imod ghostVar_update_halves (log, ((stAt log c).notify pend).pending) nm.γs.st _ _ $$ Hst Hq
      with ⟨Hst, Hq⟩
    ihave ⟨Hq8, Hts⟩ := (ghostVar_split_half nm.γs.st (1 : Qp).half _).1 $$ Hq
    ihave ⟨Hw1, Hl⟩ := (ghostVar_split_half nm.γs.st (1 : Qp).half.half _).1 $$ Hq8
    ihave Hix := Hlb $$ %(((stAt log c).notify pend).pending) Hl
    imod HcA $$ [Hix HbA] with -
    · inext
      iapply HbA $$ Hix
    imod monoListAuthOwn_update (mvcc.commitLog log pend) (commitLog_prefix log pend) $$ Hnl
      with ⟨Hnl, -⟩
    imod Hclose' $$ [Hwt' Hgw Hts Htw Han] with -
    · inext
      skip
      iexists ws, log, ((stAt log c).notify pend).pending, tw, anc
      iframe Hwt' Hgw Hts Htw Han Htf Haf
      ipureintro; exact Hok
    imod Hclose $$ [Hs Hst Hcr Hsl Hnl] with -
    · inext
      iexists (stAt log c).notify pend
      simp only [stAt_notify_log, stAt_notify_crev, stAt_notify_notifiedLog]
      iframe Hs Hst Hcr Hsl Hnl Hnx1 Hnx Hco
      rw [logCh_commitLog]
      iexact Hrc'
    imodintro
    -- the commit step
    iauintro
    unfold atomic_acc
    iinv Hinv with ⟨%σ2, >Hs, >Hst, >Hcr, >Hsl, >Hnl, >#Hnx1', >#Hnx2', >#Hrc2, >#Hco'⟩ Hclose
    iinv Ht with ⟨%ws2, %tl2, %tp2, %tw2, %anc2, >Hwt', >Hgw, >Hts, >Htw, >Han, >#Htf, >#Haf, >%Hok2⟩
      Hclose'
    iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ((⊤ \ ↑mvccN) \ ↑kvsN) \ ↑winTieN from
      Std.LawfulSet.empty_subset)
    iintro Hclose2
    isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
    iexists σ2
    iframe Hs
    isplit
    · iintro Hs
      imod Hclose2 with -
      imod Hclose' $$ [Hwt' Hgw Hts Htw Han] with -
      · inext
        skip
        iexists ws2, tl2, tp2, tw2, anc2
        iframe Hwt' Hgw Hts Htw Han Htf Haf
        ipureintro; exact Hok2
      imod Hclose $$ [Hs Hst Hcr Hsl Hnl] with -
      · inext
        iexists σ2
        iframe Hs Hst Hcr Hsl Hnl Hnx1' Hnx2' Hrc2 Hco'
      imodintro
      iframe Hw1 Hw2 Hwt Hst1 Hu
    · iintro ⟨%Hσ2, Hs⟩
      imod Hclose2 with -
      subst Hσ2
      simp only [stAt_notify_log, stAt_notify_crev, stAt_notify_notifiedLog, stAt_notify_commit]
      ihave %Hag := ghostVar_agree nm.γs.st _ _ _ _ $$ Hw1 Hts
      simp only [Prod.mk.injEq] at Hag
      obtain ⟨rfl, rfl⟩ := Hag
      -- the link's eighth to the committed log: a bump for a non-empty commit
      iinv HiA with HA HcA
      imod HA with HA
      icases hAt $$ [$Hpub $HA $Hst1] with ⟨Hst1, Hix, HbA⟩
      iunfold unbumpWit at Hu
      icases Hu with ⟨%nmu, #Hpu, Hu⟩
      ihave #Hpub2 : latePub γw nm $$ []
      · iexact Hpub
      iunfold latePub at Hpub2 Hpu
      icombine Hpub2 Hpu gives %Hnu
      obtain ⟨-, Hnu⟩ := Hnu
      have Hnu' := Option.some_inj.mp Hnu
      subst nmu
      icases ixLinkAt_commit γr γw nm sA pend log hpd $$ [$Hpub $Hix $Hnt $Hu] with ⟨%x, Hl, Hlb⟩
      ihave %Hagl := ghostVar_agree nm.γs.st _ _ _ _ $$ Hw1 Hl
      subst x
      ihave Hq8 := (ghostVar_split_half nm.γs.st (1 : Qp).half.half _).2 $$ [Hw1 Hl]
      · iframe
      ihave Hq := (ghostVar_split_half nm.γs.st (1 : Qp).half _).2 $$ [Hq8 Hts]
      · iframe
      imod ghostVar_update_halves (mvcc.commitLog log pend, (none : Option (List mvcc.Change)))
        nm.γs.st _ _ $$ Hst Hq with ⟨Hst, Hq⟩
      ihave ⟨Hq8, Hts⟩ := (ghostVar_split_half nm.γs.st (1 : Qp).half _).1 $$ Hq
      ihave ⟨Hw1, Hl⟩ := (ghostVar_split_half nm.γs.st (1 : Qp).half.half _).1 $$ Hq8
      ihave ⟨Hix, Hbw⟩ := Hlb $$ %rfl Hl
      imod HcA $$ [Hix HbA] with -
      · inext
        iapply HbA $$ Hix
      imod monoListAuthOwn_update (mvcc.commitLog log pend) (commitLog_prefix log pend) $$ Hsl
        with ⟨Hsl, -⟩
      ihave %Hwa := ghostVar_agree γt.w _ _ _ _ $$ Hwt Hgw
      -- the tie: an anchor in the open window
      imod (tie_anchor Nx γl γt pend Hwa.symm Hok2 HT) $$ [Han Hwit Hnx] with ⟨%anc', Han, #Haf', %Hok'⟩
      · iframe Han Haf Hwit Hnx
      imod Hclose' $$ [Hwt' Hgw Hts Htw Han] with -
      · inext
        iexists ws2, mvcc.commitLog log pend, (none : Option (List mvcc.Change)), tw2, anc'
        iframe Hwt' Hgw Hts Htw Han Htf Haf'
        ipureintro; exact Hok'
      imod Hclose $$ [Hs Hst Hcr Hsl Hnl] with -
      · inext
        iexists stAt (mvcc.commitLog log pend) c
        simp only [stAt_log, stAt_crev, stAt_pending, stAt_notifiedLog]
        iframe Hs Hst Hcr Hsl Hnl Hnx Hrc2 Hco'
      imodintro
      iunfold wStQ
      iunfold winTok
      iframe Hw1 Hw2 Hwt Hst1 Hbw

/-- I-L. Both write steps use the mirror at the pending state and
restore it at that state. The link may contain other resources. -/
theorem au_end_tie_link_at (Hp : persistent.law (GF := GF)) (kv : GoInterface) (γ : MvccName)
    (γs : KVSNames) (Fr : Prop) (γl : GName) (γt : WTNames) (γA : ApplyNames) (Rw : TRow GF) (γr : SrvRaft)
    (γw : GName) (nm : SrvLate) (hnm : nm.γs = γs) (sA : ApplyState) (hpd : sA.pending = true)
    (log : mvcc.Log) (c : Int) (pend : List mvcc.Change) (w : Option LWin)
    (Lk : TLink GF)
    (hAt : latePub (GF := GF) γw nm ∗ consInv γA Rw Lk ∗ ghostVar γA.st (1 : Qp).half sA ⊢
      ghostVar γA.st (1 : Qp).half sA ∗ ixLinkAt γr nm sA ∗ (ixLinkAt γr nm sA -∗ consInv γA Rw Lk)) :
    kvStoreInvG (GF := GF) kv γ Nx Cp γs ⊢ winTieInv Nx Fr γl γs γt -∗
      inv applyN (consInv γA Rw Lk) -∗ latePub γw nm -∗
      wStQ γs (1 : Qp).half.half.half log c -∗ winTok γt w -∗ Nx (mvcc.commitLog log pend) -∗
      □ (⌜pend ≠ []⌝ -∗ srvNxT γr γw (mvcc.commitLog log pend)) -∗
      ⌜pend ≠ [] → ∀ (s : Nat) (T : GMap LeaseItem w64), w = some (s, T) →
        T = itemsOfLog (mvcc.commitLog log pend)⌝ -∗
      winWit γl w (itemsOfLog (mvcc.commitLog log pend)) -∗ applyThread γA sA -∗ unbumpWit γw -∗
        auEnd γ (stAt log c) pend
          iprop(wStQ γs (1 : Qp).half.half.half (mvcc.commitLog log pend) c ∗ winTok γt w ∗
            applyThread γA sA ∗ ((⌜pend = []⌝ ∗ unbumpWit γw) ∨ bumpWit γw)) := by
  haveI := kvStoreInvG_persistent Hp kv γ Nx Cp γs
  iintro #Hk #Ht #HiA #Hpub Hw Hwt #Hnx #Hnt %HT #Hwit HsA Hu
  iunfold applyThread at HsA
  icases HsA with ⟨Hst1, Hcu⟩
  ihave Hau := au_end_tie_link_atS Nx Cp Hp kv γ γs Fr γl γt γA Rw γr γw nm hnm sA hpd log c pend w Lk hAt
    $$ Hk Ht HiA Hpub Hw Hwt Hnx Hnt [] Hwit Hst1 Hu
  · ipureintro; exact HT
  iapply (auEnd_wand γ (stAt log c) pend) $$ Hau
  iintro ⟨Hw, Hwt, Hst1, Hr⟩
  iunfold applyThread
  iframe Hw Hwt Hst1 Hcu Hr

/-- **A write's end at the server, with the link** (round 2, a5 part 2): `au_end_tie` at the apply thread's eighth
of the mirror, with the link's eighth (the protocol invariant, the late slot published at `nm`, whose mirror is the
store's `γs`), the apply thread's part of the protocol at a state `sA` with the entry in flight, and the entry's
target for a non-empty commit (`srvNxT`). Both steps move the link's eighth with the others; the commit step gives
the apply thread's part back with, after a non-empty commit, the bump witness. -/
theorem au_end_tie_link (Hp : persistent.law (GF := GF)) (kv : GoInterface) (γ : MvccName)
    (γs : KVSNames) (Fr : Prop) (γl : GName) (γt : WTNames) (γA : ApplyNames) (Rw : TRow GF) (γr : SrvRaft)
    (γw : GName) (nm : SrvLate) (hnm : nm.γs = γs) (sA : ApplyState) (hpd : sA.pending = true)
    (log : mvcc.Log) (c : Int) (pend : List mvcc.Change) (w : Option LWin) :
    kvStoreInvG (GF := GF) kv γ Nx Cp γs ⊢ winTieInv Nx Fr γl γs γt -∗
      inv applyN (consInv γA Rw (srvLink γr γw)) -∗ latePub γw nm -∗
      wStQ γs (1 : Qp).half.half.half log c -∗ winTok γt w -∗ Nx (mvcc.commitLog log pend) -∗
      □ (⌜pend ≠ []⌝ -∗ srvNxT γr γw (mvcc.commitLog log pend)) -∗
      ⌜pend ≠ [] → ∀ (s : Nat) (T : GMap LeaseItem w64), w = some (s, T) →
        T = itemsOfLog (mvcc.commitLog log pend)⌝ -∗
      winWit γl w (itemsOfLog (mvcc.commitLog log pend)) -∗ applyThread γA sA -∗ unbumpWit γw -∗
        auEnd γ (stAt log c) pend
          iprop(wStQ γs (1 : Qp).half.half.half (mvcc.commitLog log pend) c ∗ winTok γt w ∗
            applyThread γA sA ∗ ((⌜pend = []⌝ ∗ unbumpWit γw) ∨ bumpWit γw)) := by
  exact au_end_tie_link_at Nx Cp Hp kv γ γs Fr γl γt γA Rw γr γw nm hnm sA hpd log c pend w
    (srvLink γr γw) (consInv_srvLink_at γA Rw γr γw nm sA hpd)

/-- **A restore update's payload, weakened.** -/
theorem auRestore_wand (γ : MvccName) (σ' : MvccState) (Q Q' : MvccState → IProp GF) :
    auRestore γ σ' Q ⊢ (∀ σ, Q σ -∗ Q' σ) -∗ auRestore γ σ' Q' := by
  iintro Hau Hw
  iunfold auRestore at Hau
  iunfold auRestore
  iauintro
  ihave Hacc := aupd_aacc $$ Hau
  unfold atomic_acc
  imod Hacc with Hacc
  isimp only [texist_cons, texist_nil, Std.Tele.app, ULift.down] at Hacc
  icases Hacc with ⟨%x, Hx, Hcl⟩
  imodintro
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists x
  iframe Hx
  isplit
  · iintro Hx
    icases Hcl with ⟨Hab, -⟩
    imod Hab $$ Hx with Hau
    imodintro
    iframe Hau Hw
  · iintro Hx
    icases Hcl with ⟨-, Hco⟩
    isimp only [tforall_cons, tforall_nil, Std.Tele.app, ULift.down] at Hco
    imod Hco $$ Hx with HQ
    imodintro
    iapply Hw $$ HQ

/-- (d6 round (B) B2, gap (ii) in Go's order) **A restore at the server, with the link's lent eighth** (`KV.Restore`, after
the swap lent the link, `srvLink_lend`): `au_restore_tie` at the apply thread's eighth and the lent one, joined into the
quarter it takes; the post splits them again, both at the restored log. The link is re-formed from the lent eighth after
the call (`srvLink_relink_restore`). -/
theorem au_restore_tie_link (Hp : persistent.law (GF := GF)) (kv : GoInterface) (γ : MvccName)
    (γs : KVSNames) (Fr : Prop) (γl : GName) (γt : WTNames) (log log' : mvcc.Log) (c c' : Int)
    (v : mvcc.Log × Option (List mvcc.Change)) (hl : log <+: log') (hc : c ≤ c') :
    kvStoreInvG (GF := GF) kv γ Nx Cp γs ⊢ winTieInv Nx Fr γl γs γt -∗
      wStQ γs (1 : Qp).half.half.half log c -∗ ghostVar γs.st (1 : Qp).half.half.half v -∗ crOwn γs c -∗
      winTok γt none -∗ Nx log' -∗ Cp c' -∗
        auRestore γ (stAt log' c') (fun σ => iprop(⌜σ = stAt log c⌝ ∗
          wStQ γs (1 : Qp).half.half.half log' c' ∗
          ghostVar γs.st (1 : Qp).half.half.half (log', (none : Option (List mvcc.Change))) ∗
          crOwn γs c' ∗ winTok γt none)) := by
  haveI := fun σ => Hp.2.2.2.2.2.1 γ σ
  haveI := kvStoreInvG_persistent Hp kv γ Nx Cp γs
  iintro #Hk #Ht Hw Hl Hc Hwt #Hnx #Hcp
  iunfold wStQ at Hw
  icases Hw with ⟨Hw1, Hw2⟩
  ihave %Hag := ghostVar_agree γs.st _ _ _ _ $$ Hw1 Hl
  subst Hag
  ihave Hq := (ghostVar_split_half γs.st (1 : Qp).half.half (log, (none : Option (List mvcc.Change)))).2 $$ [Hw1 Hl]
  · iframe
  ihave HAU := au_restore_tie Nx Cp Hp kv γ γs Fr γl γt log log' c c' hl hc $$ Hk Ht [Hq Hw2] Hc Hwt Hnx Hcp
  · iunfold wStQ; iframe
  iapply (auRestore_wand γ (stAt log' c')) $$ HAU
  iintro %σ ⟨%Hσ, Hw, Hc, Hwt⟩
  iunfold wStQ at Hw
  icases Hw with ⟨Hq, Hw2⟩
  ihave ⟨Hw1, Hl⟩ := (ghostVar_split_half γs.st (1 : Qp).half.half _).1 $$ Hq
  iunfold wStQ
  iframe Hw1 Hw2 Hl Hc Hwt
  ipureintro; exact Hσ

end laws

end srvApi
end EtcdGrove
end Perennial
