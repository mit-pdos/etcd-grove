/-
**Late readers** (the late-reader stage, 2026-12-05, `notes/late-reader-plan.md`): a reader that gives
its slot of the readers' pool back before its read transaction's `RUnlock` (`hashByRev`, which
releases `s.mu` while its transaction is still held), and comes back after it; the pool's late part
(`lateBody`, `InvStore.lean`), its allocation, and how a restore ends an epoch. Lean-first (no Rocq
counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.InvStore

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

namespace mvcc

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.mvcc

section late
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- **The readers' pool's late readers at the start** (the late-reader stage): from the epochs' map
empty, epoch `0` with no late reader and no past epoch. -/
theorem lateBody_alloc (γ : StoreNames) (o : StoreObjs) :
    ghostMapAuth (GF := GF) γ.rc 1 (∅ : GMap Nat (GName × PhysNames)) ⊢ |==> lateBody γ o 0 := by
  iintro Hm
  imod ownTokAuth_alloc (GF := GF) with ⟨%g, Hg⟩
  imod ghost_map_insert_persist (GF := GF) (γ := γ.rc) (m := (∅ : GMap Nat (GName × PhysNames)))
    (0 : Nat) (g, γ.phys) rfl $$ Hm with ⟨Hm, #He⟩
  imodintro
  iunfold lateBody
  iexists 0, g, ∅
  iframe Hm He Hg
  isplitr
  · ipureintro
    intro e' v h
    exact absurd h (by simp [EmptyCollection.emptyCollection, GMap.empty])
  isplitl []
  · rw [List.replicate_zero]; iapply BigSepL.bigSepL_nil_intro; iempintro
  iapply BigSepM.bigSepM_empty.2
  iempintro

theorem rep_map (P Q : IProp GF) (h : P ⊢ Q) : ∀ n : Nat,
    ([∗list] _x ∈ List.replicate n (), P) ⊢ [∗list] _x ∈ List.replicate n (), Q
  | 0 => by rw [List.replicate_zero]; iintro -; iapply BigSepL.bigSepL_nil_intro; iempintro
  | n + 1 => by
    rw [List.replicate_succ]
    iintro H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨H1, H⟩
    iapply BigSepL.bigSepL_cons.2
    isplitl [H1]
    · iapply h $$ H1
    · iapply rep_map P Q h n $$ H

theorem lateStash_withPhys (γ : StoreNames) (p : PhysNames) (g : GName) :
    lateStash (GF := GF) (γ.withPhys p) g = lateStash γ g := rfl

/-- **A restore ends the epoch** (the late-reader stage): the current epoch's `l` late readers become
the past epoch's, its stash the authority over their tickets and `l` new idle readers' tickets (the
idle slots the restore refills for them, `k + l` in all); their open shares of the old backend out,
for its `Close` (their slots of the old index dropped); a new epoch at the new names `p'` and objects
`o'`, with no late reader. -/
theorem lateBody_switch (γ : StoreNames) (o o' : StoreObjs) (p' : PhysNames) (k l : Nat) :
    ⊢ ownTokAuth (GF := GF) γ.tk k -∗ lateBody γ o l ==∗
      ownTokAuth γ.tk (k + l) ∗ lateBody (γ.withPhys p') o' 0 ∗
        [∗list] _x ∈ List.replicate l (), storeOpen γ := by
  iintro Ha Hl
  iunfold lateBody at Hl
  icases Hl with ⟨%e, %g, %M, Hm, %HM, -, Hg, Hsl, Hst⟩
  imod ownTokAuth_add l γ.tk k $$ Ha with ⟨Ha, Ht⟩
  imod ownTokAuth_alloc (GF := GF) with ⟨%g', Hg'⟩
  have hfresh : (M.insert e (g, γ.phys)).lookup (e + 1) = none := by
    show (if e = e + 1 then some (g, γ.phys) else M.lookup (e + 1)) = none
    rw [if_neg (show ¬ e = e + 1 by omega)]
    cases h : M.lookup (e + 1) with
    | none => rfl
    | some v => exact absurd (HM _ _ h) (by omega)
  imod ghost_map_insert_persist (GF := GF) (γ := γ.rc) (m := M.insert e (g, γ.phys)) (e + 1) (g', p')
    hfresh $$ Hm with ⟨Hm, #He'⟩
  have hMe : Iris.Std.PartialMap.get? M e = none := by
    show M.lookup e = none
    cases h : M.lookup e with
    | none => rfl
    | some v => exact absurd (HM _ _ h) (by omega)
  imodintro
  iframe Ha
  isplitr [Hsl]
  · iunfold lateBody
    iexists e + 1, g', M.insert e (g, γ.phys)
    simp only [StoreNames.withPhys_rc, StoreNames.withPhys_phys, lateStash_withPhys]
    iframe Hm He' Hg'
    isplitr
    · ipureintro
      intro e' v h
      have h' : (if e = e' then some (g, γ.phys) else M.lookup e') = some v := h
      by_cases he : e = e'
      · omega
      · rw [if_neg he] at h'; have := HM _ _ h'; omega
    isplitl []
    · rw [List.replicate_zero]; iapply BigSepL.bigSepL_nil_intro; iempintro
    iapply (BigSepM.bigSepM_insert (Φ := fun (_ : Nat) (v : GName × PhysNames) => lateStash (GF := GF) γ v.1)
      hMe).2
    iframe Hst
    iunfold lateStash
    iexists l
    iframe Hg Ht
  · iapply rep_map (lateSlot γ o) (storeOpen γ) ?_ l $$ Hsl
    iintro H
    iunfold lateSlot at H
    icases H with ⟨-, H⟩
    iexact H

/-- **A late reader's ticket** (the late-reader stage): its epoch `e`'s entry, `(g, γ.phys)` (the
physical names it read at), persistent, and a ticket of the epoch's late readers `g`. -/
def lateTicket (γ : StoreNames) (e : Nat) (g : GName) : IProp GF :=
  iprop(e ↪[γ.rc]□ (g, γ.phys) ∗ ownToks g 1)

/-- **A transaction leaves its slot late** (one later credit; the late-reader stage): at its pin,
before it releases `s.mu` with its read transaction still held (`hashByRev`), it leaves its index
slot and its open share in the readers' pool (`lateSlot`), with its checked-out ticket: its deposit
back (for `s.mu`'s `RUnlock`) and a late reader's ticket of the current epoch. -/
theorem readerPool_detach (γ : StoreNames) (dq : DFrac) (o : StoreObjs) :
    ⊢ £ 1 -∗ readerPool (GF := GF) γ -∗ curAt γ dq o -∗ lateSlot γ o -∗ ownToks γ.tko 1 ={⊤}=∗
      (∃ e g, lateTicket γ e g) ∗ wDep γ ∗ curAt γ dq o := by
  iintro Hlc #Hp Hpin H1 Hto
  iunfold readerPool at Hp
  imod inv_acc (E := ⊤) (N := poolN) (P := iprop(∃ (p : PhysNames) (o : StoreObjs),
      curAt (GF := GF) (γ.withPhys p) (DFrac.own (1 : Qp).half.half.half) o ∗
        poolBody (γ.withPhys p) o))
    (by exact CoPset.subseteq_top) $$ Hp with ⟨HP, Hclose⟩
  imod (lc_fupd_elim_later (P := iprop(∃ (p : PhysNames) (o : StoreObjs),
      curAt (GF := GF) (γ.withPhys p) (DFrac.own (1 : Qp).half.half.half) o ∗
        poolBody (γ.withPhys p) o))) $$ Hlc HP with HP
  icases HP with ⟨%p, %o', Hc, HP⟩
  ihave %Hv := curAt_pin γ p _ _ o o' $$ [Hpin Hc]
  · iframe Hpin Hc
  obtain ⟨rfl, rfl⟩ := Hv
  rw [StoreNames.withPhys_self]
  iunfold poolBody at HP
  icases HP with ⟨%k, %j, %w, %r, %l, Ha, Hao, Haw, Har, Hs, Hds, Hws, Hlt, %Hk⟩
  icombine Hao Hto gives %Hle
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  imod ownTokAuth_delete_S γ.tko j' $$ Hao Hto with Hao
  rw [List.replicate_succ]
  icases BigSepL.bigSepL_cons.1 $$ Hds with ⟨Hd, Hds⟩
  iunfold lateBody at Hlt
  icases Hlt with ⟨%e, %g, %M, Hm, %HM, #He, Hg, Hsl, Hst⟩
  imod ownTokAuth_S g l $$ Hg with ⟨Hg, Htg⟩
  imod Hclose $$ [Hc Ha Hao Haw Har Hs Hds Hws Hm Hg Hsl Hst H1] with -
  · inext
    iexists γ.phys, o'
    rw [StoreNames.withPhys_self]
    iframe Hc
    iunfold poolBody
    iexists k, j', w, r, l + 1
    iframe Ha Hao Haw Har Hs Hds Hws
    isplitl [Hm Hg Hsl Hst H1]
    · iunfold lateBody
      iexists e, g, M
      iframe Hm He Hg Hst
      isplitl []
      · ipureintro; exact HM
      rw [List.replicate_succ]; iapply BigSepL.bigSepL_cons.2; iframe H1 Hsl
    ipureintro; omega
  imodintro
  iframe Hd Hpin
  iexists e, g
  iunfold lateTicket
  iframe He Htg

/-- **A late reader comes back** (one later credit; the late-reader stage), after its read
transaction's `RUnlock`, with its ticket and what `RUnlock` gave back (`RD`, which with the open share
it left makes a reader's token of the physical names `p` it read at): an idle reader's ticket. If its epoch is still the current one, its slot is idle again, with
the backend slot; otherwise (a restore has run since) the backend slot is dropped (the old backend's)
and the ticket is its epoch's stash's. -/
theorem readerPool_lateIn (γ : StoreNames) (p : PhysNames) (e : Nat) (g : GName) (RD : IProp GF) :
    ⊢ £ 1 -∗ readerPool (GF := GF) γ -∗ lateTicket (γ.withPhys p) e g -∗ RD -∗
      □ (RD ∗ storeOpen (γ.withPhys p) -∗ storeRT (γ.withPhys p)) ={⊤}=∗ ownToks γ.tk 1 := by
  iintro Hlc #Hp Ht Hrd #Hw
  iunfold lateTicket at Ht
  icases Ht with ⟨#He, Htg⟩
  ihave #He : e ↪[γ.rc]□ (g, p) $$ [He]
  · iExactEq He; rfl
  iunfold readerPool at Hp
  imod inv_acc (E := ⊤) (N := poolN) (P := iprop(∃ (p : PhysNames) (o : StoreObjs),
      curAt (GF := GF) (γ.withPhys p) (DFrac.own (1 : Qp).half.half.half) o ∗
        poolBody (γ.withPhys p) o))
    (by exact CoPset.subseteq_top) $$ Hp with ⟨HP, Hclose⟩
  imod (lc_fupd_elim_later (P := iprop(∃ (p : PhysNames) (o : StoreObjs),
      curAt (GF := GF) (γ.withPhys p) (DFrac.own (1 : Qp).half.half.half) o ∗
        poolBody (γ.withPhys p) o))) $$ Hlc HP with HP
  icases HP with ⟨%p0, %o0, Hc, HP⟩
  iunfold poolBody at HP
  icases HP with ⟨%k, %j, %w, %r, %l, Ha, Hao, Haw, Har, Hs, Hds, Hws, Hlt, %Hk⟩
  iunfold lateBody at Hlt
  icases Hlt with ⟨%e0, %g0, %M, Hm, %HM, #He0, Hg, Hsl, Hst⟩
  ihave Hm : ghostMapAuth (GF := GF) γ.rc 1 (M.insert e0 (g0, p0)) $$ [Hm]
  · iExactEq Hm; rfl
  ihave #He0 : e0 ↪[γ.rc]□ (g0, p0) $$ [He0]
  · iExactEq He0; rfl
  ihave Hst : [∗map] _e' ↦ v ∈ M, lateStash (GF := GF) γ v.1 $$ [Hst]
  · iExactEq Hst; rfl
  ihave Ha : ownTokAuth (GF := GF) γ.tk k $$ [Ha]
  · iExactEq Ha; rfl
  icombine Hm He gives %Hlk
  by_cases hee : e0 = e
  · -- the current epoch: the slot idle again
    subst hee
    have hcur : (g, p) = (g0, p0) := by
      have h' : (if e0 = e0 then some (g0, p0) else M.lookup e0) = some (g, p) := Hlk
      rw [if_pos rfl] at h'
      exact (Option.some.inj h').symm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hcur
    icombine Hg Htg gives %Hle
    obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
    imod ownTokAuth_delete_S g l' $$ Hg Htg with Hg
    rw [List.replicate_succ]
    icases BigSepL.bigSepL_cons.1 $$ Hsl with ⟨H1, Hsl⟩
    imod ownTokAuth_S γ.tk k $$ Ha with ⟨Ha, Htk⟩
    imod Hclose $$ [Hc Ha Hao Haw Har Hs Hds Hws Hm Hg Hsl Hst H1 Hrd] with -
    · inext
      iexists p, o0
      iframe Hc
      iunfold poolBody
      iexists k + 1, j, w, r, l'
      isplitl [Ha]
      · iExactEq Ha; rfl
      iframe Hao Haw Har Hds Hws
      isplitl [Hs H1 Hrd]
      · rw [List.replicate_succ]
        iapply BigSepL.bigSepL_cons.2
        iframe Hs
        iunfold lateSlot at H1
        icases H1 with ⟨Hi, Ho⟩
        iunfold idxSlot
        iframe Hi
        ihave Hrt := Hw $$ [Hrd Ho]
        · iframe Hrd; iExactEq Ho; rfl
        iExactEq Hrt; rfl
      isplitl [Hm Hg Hsl Hst]
      · iunfold lateBody
        iexists e0, g, M
        isplitl [Hm]
        · iExactEq Hm; rfl
        isplitl []
        · ipureintro; exact HM
        isplitl []
        · iExactEq He0; rfl
        iframe Hg Hsl
        iExactEq Hst; rfl
      ipureintro; omega
    imodintro
    iExactEq Htk; rfl
  · -- a past epoch: its stash's ticket, the backend slot dropped
    have hMe : Iris.Std.PartialMap.get? M e = some (g, p) := by
      have h' : (if e0 = e then some (g0, p0) else M.lookup e) = some (g, p) := Hlk
      rw [if_neg hee] at h'
      exact h'
    icases (BigSepM.bigSepM_delete (Φ := fun (_ : Nat) (v : GName × PhysNames) =>
      lateStash (GF := GF) γ v.1) hMe).1 $$ Hst with ⟨Hs1, Hst⟩
    iunfold lateStash at Hs1
    icases Hs1 with ⟨%a, Hga, Hta⟩
    icombine Hga Htg gives %Hle
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    imod ownTokAuth_delete_S g a' $$ Hga Htg with Hga
    icases ownToks_add_1 1 a' γ.tk $$ Hta with ⟨Hta, Htk⟩
    imod Hclose $$ [Hc Ha Hao Haw Har Hs Hds Hws Hm Hg Hsl Hst Hga Hta] with -
    · inext
      iexists p0, o0
      iframe Hc
      iunfold poolBody
      iexists k, j, w, r, l
      isplitl [Ha]
      · iExactEq Ha; rfl
      iframe Hao Haw Har Hs Hds Hws
      isplitl [Hm Hg Hsl Hst Hga Hta]
      · iunfold lateBody
        iexists e0, g0, M
        isplitl [Hm]
        · iExactEq Hm; rfl
        isplitl []
        · ipureintro; exact HM
        isplitl []
        · iExactEq He0; rfl
        iframe Hg Hsl
        iapply (BigSepM.bigSepM_delete (Φ := fun (_ : Nat) (v : GName × PhysNames) =>
          lateStash (GF := GF) (γ.withPhys p0) v.1) hMe).2
        isplitl [Hga Hta]
        · iunfold lateStash
          iexists a'
          iframe Hga
          iExactEq Hta; rfl
        iExactEq Hst; rfl
      ipureintro; omega
    imodintro
    iExactEq Htk; rfl

end late

end mvcc

end EtcdGrove
end Perennial
