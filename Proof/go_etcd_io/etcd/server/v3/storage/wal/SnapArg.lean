/-
**The snapshot `SaveSnapshot` is given** (2026-12-12, pbfrac; ledger 2026-12-12, "`wal.WAL.SaveSnapshot.spec` ...
route O"): `SaveSnapshot`'s proof needs four things of its argument `e`, here the fields of `WalSnapArgOk Mr Sv`
for a predicate `Sv sp md al cs` that the call keeps and gives back: `e` is not nil, `ValidateSnapshotForWrite(e)`
succeeds, `pbutil.MustMarshalMessage(e)` encodes it as `Mr.encSnap md al`, `e.GetIndex()` reads `md`'s index. Two
instances: the frozen snapshot (`walSnapAt`, `walSnapArgOk_frozen`), and the owned one (`walSnapOwnAt`,
`walSnapArgOk_owned`, given back owned), each from its callees' specs. So `SaveSnapshot` has one proof for
both (`WAL__SaveSnapshot.lean`, `WAL__SaveSnapshotPreNE.lean`).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.wal.walpb.ValidateSnapshotForWrite
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot__GetIndex
public import Spec.go_etcd_io.etcd.pkg.v3.pbutil.MustMarshalMessageWalSnap

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open WalEnc

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **What `SaveSnapshot` needs of its snapshot predicate `Sv`** (see the file header). -/
structure WalSnapArgOk (Mr : WalMarshal) (Sv : Loc → SnapshotMetadataM → Bool → Bool → IProp GF) : Prop where
  ne : ∀ sp md al cs, Sv sp md al cs ⊢ ⌜sp ≠ null⌝ ∗ Sv sp md al cs
  validate : ∀ sp md al cs, (md.Index' = W64 0 ∨ cs = true) →
    {{ Sv sp md al cs }}
      (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.walpb.ValidateSnapshotForWrite)) (Val #sp))
    {{ RET #GoInterface.nil; Sv sp md al cs }}
  marshal : ∀ sp md al cs, (Mr.encSnap md al).length < 2 ^ 48 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.pbutil ∗ Sv sp md al cs }}
      (App (Val (@! go_etcd_io.etcd.pkg.v3.pbutil.MustMarshalMessage))
        (Val #(interface.mkOk
          (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty) #sp)))
    {{ (d : GoSlice), RET #d;
        ⌜d ≠ slice.nil⌝ ∗ d ↦* Mr.encSnap md al ∗ ownSliceCap w8 d (DFrac.own 1) ∗ Sv sp md al cs }}
  getIndex : ∀ sp md al cs,
    {{ Sv sp md al cs }}
      (App (Val (sp @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
        @!! go!"GetIndex")) (Val #()))
    {{ RET #md.Index'; Sv sp md al cs }}

set_option goose.wp.extras true

/-- **The frozen snapshot** (`walSnapAt`, persistent). -/
theorem walSnapArgOk_frozen (Mr : WalMarshal)
    (wp_Validate : go_etcd_io.etcd.server.v3.storage.wal.walpb.ValidateSnapshotForWrite.spec
      (GF := GF) (hG := hG))
    (wp_GetIndex : go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.GetIndex.spec (GF := GF)
      (hG := hG))
    (wp_Marshal : go_etcd_io.etcd.pkg.v3.pbutil.MustMarshalMessage.specWalSnap (GF := GF) Mr) :
    WalSnapArgOk (GF := GF) Mr (walSnapAt Mr) where
  ne := by
    intro sp md al cs
    try dsimp only
    iintro #Hs
    isplitr
    · ihave #Hs0 := Hs
      iunfold walSnapAt at Hs0
      icases Hs0 with ⟨%c, Hsr, -⟩
      iapply snapRoC_ne sp c
      iexact Hsr
    · iexact Hs
  validate := by
    intro sp md al cs hcs
    try dsimp only
    wp_start_folded as #Hs
    wp_apply (wp_Validate Mr sp md al cs hcs) $$ []
    · iexact Hs
    iapply HΦ
    iexact Hs
  marshal := by
    intro sp md al cs hsz
    try dsimp only
    wp_start_folded as #Hs
    wp_apply (wp_Marshal sp md al cs hsz) $$ [] as %d ⟨%Hdn, Hd, Hdc⟩
    · iframe #
    iapply HΦ
    iframe Hd Hdc
    isplitr
    · ipureintro; exact Hdn
    iexact Hs
  getIndex := by
    intro sp md al cs
    try dsimp only
    wp_start_folded as #Hs
    ihave #HsIT := walSnapAt_idTerm Mr sp md al cs $$ Hs
    wp_apply (wp_GetIndex sp (md.Index', md.Term')) $$ []
    · iexact HsIT
    iapply HΦ
    iexact Hs

/-- **The owned snapshot** (`walSnapOwnAt`), given back owned. -/
theorem walSnapArgOk_owned (Mr : WalMarshal)
    (wp_Validate : go_etcd_io.etcd.server.v3.storage.wal.walpb.ValidateSnapshotForWrite.specOwned
      (GF := GF) (hG := hG))
    (wp_GetIndex : go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.GetIndex.specOwned (GF := GF)
      (hG := hG))
    (wp_Marshal : go_etcd_io.etcd.pkg.v3.pbutil.MustMarshalMessage.specWalSnapOwned (GF := GF) Mr) :
    WalSnapArgOk (GF := GF) Mr (walSnapOwnAt Mr) where
  ne := by
    intro sp md al cs
    try dsimp only
    iintro Hs
    iunfold walSnapOwnAt at Hs
    icases Hs with ⟨%c, Hown, %Hc⟩
    iunfold snapOwnAny at Hown
    icases Hown with ⟨%sc, %csc, Hown⟩
    ihave %Hn := snapOwnP_ne _ _ _ _ $$ Hown
    isplitr
    · ipureintro; exact Hn
    iunfold walSnapOwnAt
    iexists c
    isplitl
    · iunfold snapOwnAny; iexists sc, csc; iexact Hown
    ipureintro; exact Hc
  validate := fun sp md al cs hcs => wp_Validate Mr sp md al cs hcs
  marshal := fun sp md al cs hsz => wp_Marshal sp md al cs hsz
  getIndex := by
    intro sp md al cs
    try dsimp only
    wp_start_folded as Hs
    iunfold walSnapOwnAt at Hs
    icases Hs with ⟨%c, Hown, %Hc⟩
    wp_apply (wp_GetIndex sp c) $$ [$Hown] as Hown
    rw [Hc.2.1, Option.getD_some]
    iapply HΦ
    iunfold walSnapOwnAt
    iexists c
    iframe Hown
    ipureintro; exact Hc

/-- **The owned snapshot, its conf state pointer pinned at `pc`** (`walSnapOwnAtP Mr pc`, given back at the same
`pc`; 2026-12-12, pinsnap, ledger 2026-12-12 G8). -/
theorem walSnapArgOk_ownedAt (Mr : WalMarshal) (pc : Loc)
    (wp_Validate : go_etcd_io.etcd.server.v3.storage.wal.walpb.ValidateSnapshotForWrite.specOwnedAt
      (GF := GF) (hG := hG))
    (wp_GetIndex : go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.GetIndex.specOwnedAt (GF := GF)
      (hG := hG))
    (wp_Marshal : go_etcd_io.etcd.pkg.v3.pbutil.MustMarshalMessage.specWalSnapOwnedAt (GF := GF) Mr) :
    WalSnapArgOk (GF := GF) Mr (walSnapOwnAtP Mr pc) where
  ne := by
    intro sp md al cs
    try dsimp only
    iintro Hs
    iunfold walSnapOwnAtP at Hs
    icases Hs with ⟨%c, Hown, %Hc⟩
    iunfold snapOwnAnyAt at Hown
    icases Hown with ⟨%sc, %csc, Hown⟩
    ihave %Hn := snapOwnPin_ne _ _ _ _ _ $$ Hown
    isplitr
    · ipureintro; exact Hn
    iunfold walSnapOwnAtP
    iexists c
    isplitl
    · iunfold snapOwnAnyAt; iexists sc, csc; iexact Hown
    ipureintro; exact Hc
  validate := fun sp md al cs hcs => wp_Validate Mr pc sp md al cs hcs
  marshal := fun sp md al cs hsz => wp_Marshal pc sp md al cs hsz
  getIndex := by
    intro sp md al cs
    try dsimp only
    wp_start_folded as Hs
    iunfold walSnapOwnAtP at Hs
    icases Hs with ⟨%c, Hown, %Hc⟩
    wp_apply (wp_GetIndex pc sp c) $$ [$Hown] as Hown
    rw [Hc.2.1, Option.getD_some]
    iapply HΦ
    iunfold walSnapOwnAtP
    iexists c
    iframe Hown
    ipureintro; exact Hc

end defs

end EtcdGrove
end Perennial
