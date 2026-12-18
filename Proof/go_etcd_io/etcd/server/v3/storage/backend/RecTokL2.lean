/-
(#92 H7-D10e, 2026-12-09, review "h7-tb1-moves", the coordinator's ruling (B)) **The crash record's token before
and after T+B1, on the running side.** T+B1 retyped the commit invariant's crash-record token from `Bool` to
`Option Data` (`recTokD`, `InvBackend.lean`). This file keeps a verbatim copy of the l2 text (branch
`robust-scaffold-l2/2026-12-09`, identical at `2d77ecfa7c` and at `93babd4857`) of `recTokD`, `recTok`,
`recTokF`, `recClosed` and `cmtBodyK`, suffixed `_l2`, and proves the two directions that hold:

- `recTokF_l2_to_new`/`recTokF_new_to_l2`: the whole token, at the same ghost names, by a frame-preserving update
  of the full fraction (`dghostVar_retype`);
- `cmtBodyK_l2_to_new`/`cmtBodyK_new_to_l2`: the body while a client holds the backend open (`bOpen γ q`), which
  excludes the stopped and closed sides (`bOpen_stopped`), so the body is on its running side.

What does not hold, and why (review note): the stopped side's half token (the other half lies outside the body)
and the closed side's discarded token (`true` vs `some Dn`) cannot be retyped at the same names. The invariant is
created only on its running side (`cmt_alloc_crash`, `NewAlloc.lean`), at a freshly allocated token.

Checked evidence for this one move (E, #92 7599191778): delete this file, and its `etc/import-all.txt` line,
when `recTokD` next changes.

Defs tier: definitions and lemmas only, imported by nothing.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.ReadLemmas
import all Proof.go_etcd_io.etcd.server.v3.storage.backend.InvBackend

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace backend

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.backend

open OFE ORA DFracAgree in
/-- A whole `dghostVar` may change its value's type: both are stored as their encoding, and the full fraction is
exclusive (`dghostVar_update`'s proof, at two types). -/
theorem dghostVar_retype {GF : BundledGFunctors} [AllG GF] {A B : Type} [Pos.Countable A] [Pos.Countable B]
    (γ : GName) (a : A) (b : B) :
    ⊢ dghostVar (GF := GF) γ (.own 1) a ==∗ dghostVar γ (.own 1) b := by
  unfold dghostVar
  haveI : Exclusive (DFracAgree.mk (.own (1 : Qp)) (encodeO a)) := mk_exclusive
  iapply own_update γ _ (DFracAgree.mk (.own 1) (encodeO b))
    (.exclusive (mk_valid.mpr DFrac.valid_own_one))

section l2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- (verbatim l2, `2d77ecfa7c`) `recTokD` at a `Bool`. -/
def recTokD_l2 (γ : BNames) (dq : DFrac) (b : Bool) : IProp GF :=
  iprop(∃ (gm gc gt : GName) (t : Option Fs.Ino) (gk gic gout : GName),
    dghostVar γ.txb DFrac.discard ((gm, gc, gt) : GName × GName × GName) ∗
    dghostVar gt DFrac.discard ((t, gk, gic, gout) : Option Fs.Ino × GName × GName × GName) ∗ dghostVar gk dq b)

/-- (verbatim l2) -/
def recTok_l2 (γ : BNames) : IProp GF := recTokD_l2 γ (DFrac.own (1 : Qp).half) false

/-- (verbatim l2) -/
def recTokF_l2 (γ : BNames) : IProp GF := recTokD_l2 γ (DFrac.own 1) false

/-- (verbatim l2) -/
def recClosed_l2 (γ : BNames) : IProp GF := recTokD_l2 γ DFrac.discard true

/-- (verbatim l2, `2d77ecfa7c`, the names `_l2` where l2's text names the four above) `cmtBodyK`. -/
def cmtBodyK_l2 (γ : BNames) (P : BParams) (W Pk : IProp GF) (KB : Data → Data → IProp GF)
    (γt : GName) : IProp GF :=
  iprop((∃ (Dc Dl : Data) (i : Fs.Ino), inoCur γ.db (1 : Qp).half.half i ∗ dbCrashKeep γ.db i Dl Dc ∗ KB Dl Dc ∗
      fkRd γ P (Dc, ⟨∅, W64 0⟩) ∗ cmtRegs γ P W Pk Dc ∗ recTokF_l2 γ) ∨
    (bStopped γ ∗ ((∃ (Dl Dn : Data) (i : Fs.Ino), inoCur γ.db (1 : Qp).half.half i ∗ dbCrashKeep γ.db i Dl Dn ∗
        KB Dl Dn ∗ recTok_l2 γ) ∨
      (recClosed_l2 γ ∗ ((∃ (Dl Dn : Data) (i : Fs.Ino), inoCur γ.db (1 : Qp).half.half i ∗ dbFileDurC i Dn ∗
        KB Dl Dn) ∨ token γt)))))

/-- The whole token, l2 to T+B1: `false` becomes `none`, at the same names. -/
theorem recTokF_l2_to_new (γ : BNames) : recTokF_l2 (GF := GF) γ ==∗ recTokF γ := by
  unfold recTokF_l2 recTokD_l2 recTokF recTokD
  iintro ⟨%gm, %gc, %gt, %t, %gk, %gic, %gout, #Hx, #Ht, Hk⟩
  imod dghostVar_retype gk (false : Bool) (none : Option Data) $$ Hk with Hk
  imodintro
  iexists gm, gc, gt, t, gk, gic, gout
  iframe Hx Ht Hk

/-- The whole token, T+B1 to l2: `none` becomes `false`, at the same names. -/
theorem recTokF_new_to_l2 (γ : BNames) : recTokF (GF := GF) γ ==∗ recTokF_l2 γ := by
  unfold recTokF_l2 recTokD_l2 recTokF recTokD
  iintro ⟨%gm, %gc, %gt, %t, %gk, %gic, %gout, #Hx, #Ht, Hk⟩
  imod dghostVar_retype gk (none : Option Data) (false : Bool) $$ Hk with Hk
  imodintro
  iexists gm, gc, gt, t, gk, gic, gout
  iframe Hx Ht Hk

/-- **The body, l2 to T+B1, while the backend is open**: a client's `bOpen γ q` excludes the stopped and closed
sides (both hold `bStopped γ`), so the l2 body is on its running side, and its whole token retypes. (#92 landing 2b-3
stage 2) The live case holds the defragmentation mark, which l2 does not have: given here as the mark's halves unset
with no safe-range delete recorded (`none`, `none`), whose facts hold at any data. -/
theorem cmtBodyK_l2_to_new (γ : BNames) (P : BParams) (W Pk : IProp GF)
    (KB : Data → Data → IProp GF) (γt : GName) (q : Qp) :
    bOpen (GF := GF) γ q ∗ cmtBodyK_l2 γ P W Pk KB γt ∗ ghostVar γ.dmark (1 : Qp).half (none : Option Data) ∗
      ghostVar γ.dpd (1 : Qp).half (none : Option (GMap (GoString × GoString) GoString)) ==∗
      bOpen γ q ∗ cmtBodyK γ P W Pk KB γt := by
  unfold cmtBodyK_l2 cmtBodyK
  iintro ⟨Ho, (⟨%Dc, %Dl, %i, Hq, Hk, HK, Hf, Hr, Htk⟩ | ⟨#Hs, -⟩), Hm, Hd⟩
  · imod recTokF_l2_to_new γ $$ Htk with Htk
    imodintro
    iframe Ho
    ileft
    iexists Dc, Dl, i
    iframe Hq Hk HK Hf Hr Htk
    unfold dmarkOk
    iexists none, none
    iframe Hm Hd
    ipureintro
    refine ⟨fun h => absurd rfl h, ?_, ?_⟩
    · intro X hX; cases hX
    · intro D0 hD; cases hD
  · iexfalso
    iapply bOpen_stopped γ q $$ [$Ho $Hs]

/-- **The body, T+B1 to l2, while the backend is open** (the converse). -/
theorem cmtBodyK_new_to_l2 (γ : BNames) (P : BParams) (W Pk : IProp GF)
    (KB : Data → Data → IProp GF) (γt : GName) (q qg : Qp) (gd : Gen) :
    bOpen (GF := GF) γ q ∗ genCur γ.db qg (some gd) ∗ cmtBodyK γ P W Pk KB γt ==∗
      bOpen γ q ∗ cmtBodyK_l2 γ P W Pk KB γt := by
  unfold cmtBodyK_l2 cmtBodyK
  iintro ⟨Ho, Hg, (⟨%Dc, %Dl, %i, Hq, Hk, HK, Hf, Hr, Htk, -⟩ | Hsw | ⟨#Hs, -⟩)⟩
  rotate_left
  · iunfold cmtSwapK at Hsw
    iunfold cmtSwapL at Hsw
    icases Hsw with ⟨Hn, -⟩
    ihave %h := genCur_agree γ.db _ _ _ _ $$ [$Hn $Hg]
    exact absurd h (by simp)
  rotate_right
  · imod recTokF_new_to_l2 γ $$ Htk with Htk
    imodintro
    iframe Ho
    ileft
    iexists Dc, Dl, i
    iframe Hq Hk HK Hf Hr Htk
  · iexfalso
    iapply bOpen_stopped γ q $$ [$Ho $Hs]

end l2

end backend
end EtcdGrove
end Perennial
