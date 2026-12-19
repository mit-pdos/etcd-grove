/-
**Laws of mvcc's backend contract in its deletable keys** (question 5's switch, the
backend-compaction stage, `notes/backend-cmp-plan.md`; review round 4's R4-4, with R5-3: the slots
`SR`/`SRh` and the right `MW` vary too). The contract `isKeyBackendG` mentions its deletable keys
`Del` in what a read may miss (covariant: `snapThin`, the batch transaction's single-key range) and,
under its compaction condition `Cmp`, in what the compaction job may delete (contravariant). So:

- `isKeyBackendG_weaken`: a contract with compaction and deletable keys implying `Del'` is one
  without compaction (any `Cmp'` that does not hold) over `Del'`, at any slots and right (they occur
  only under `⌜Cmp⌝`: review round 14's F7). With `Del` empty (the backend's `dlNoDel`), the old
  bridge is the new one's instance (`isKeyBackendG_of_backend`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.InvStore

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace mvcc

open Iris Iris.BI Iris.ProofMode

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- A thinned snapshot over `Del` is one over any `Del'` that `Del` implies. -/
theorem snapThin_mono (m m' : Bucket) (Del Del' : GoString → IProp GF) :
    snapThin (GF := GF) m m' Del ∗ □ (∀ k, Del k -∗ Del' k) ⊢ snapThin m m' Del' := by
  iintro ⟨Hs, #Hd⟩
  iunfold snapThin at Hs
  iunfold snapThin
  icases Hs with ⟨%Hsub, #Hdel⟩
  isplitr
  · ipureintro; exact Hsub
  iintro !> %k %v %h
  iapply Hd
  iapply Hdel $$ %k %v %h

/-- A snapshot reader over `Del` is one over any `Del'` that `Del` implies. -/
theorem keyReadSnap_monoDel (View : Qp → Bucket → IProp GF) (RT NC : IProp GF)
    (Del Del' : GoString → IProp GF) (rng : Bool) (rt : GoInterfaceOk) (m : Bucket) (L : IProp GF) :
    keyReadSnap (GF := GF) View RT NC Del rng rt m L ∗ □ (∀ k, Del k -∗ Del' k) ⊢
      keyReadSnap View RT NC Del' rng rt m L := by
  iintro ⟨#H, #Hd⟩
  iunfold keyReadSnap at H
  iunfold keyReadSnap
  iintro !> %q %Φ !> Hpre HΦ
  iapply H $$ %q Hpre
  inext
  iintro ⟨Hv, %m', %Rd, %Tok, Htok, #Hl, #Hth⟩
  iapply HΦ
  iframe Hv
  iexists m', Rd, Tok
  iframe Htok Hl
  iapply snapThin_mono
  isplitl
  · iexact Hth
  iintro !>
  iexact Hd

/-- A batch transaction with compaction over `Del` is one without compaction over any `Del'` that
`Del` implies, at any right `MW'` (it occurs only under `⌜Cmp⌝`). -/
theorem batchTxSpecG_weaken {BL : Loc → backend.RView → IProp GF} {SD SD' : IProp GF} (bt : GoInterfaceOk) (View : Qp → Bucket → IProp GF) (RT WT : IProp GF)
    (PutOk : Bucket → Puts → GoString → GoString → Prop) (Del Del' : GoString → IProp GF)
    (W Dep : IProp GF) (Cmp Cmp' : Prop) (Locked : Puts → IProp GF) (P : IProp GF)
    (HF : val → IProp GF) (Rb : GMap GoString backend.BktData → IProp GF) (MW MW' : backend.FkVals → backend.VData → IProp GF) (HN : DFrac → IProp GF)
    (hC : ¬ Cmp') :
    batchTxSpecG (GF := GF) bt View RT WT PutOk Del W Dep Cmp Locked P HF Rb MW HN (BL := BL) (SD := SD) ∗
      □ (∀ k, Del k -∗ Del' k) ⊢
    batchTxSpecG bt View RT WT PutOk Del' W Dep Cmp' Locked P HF Rb MW' HN (BL := BL) (SD := SD') := by
  iintro ⟨#H, #Hd⟩
  iunfold batchTxSpecG at H
  iunfold batchTxSpecG
  icases H with ⟨#H1, #H2, #H3, #H4, #H5, #H6, -, -, #H9, #H10⟩
  iframe H1 H2 H3 H4 H6 H9 H10
  isplitr
  · iintro !> %l %q %m %b %key %k %dq %Φ !> Hpre HΦ
    iapply H5 $$ %l %q %m %b %key %k %dq Hpre
    inext
    iintro %ks %vs ⟨%Rd, %T, HT, Hback, #Hcap, Hv, Hkey, Hr⟩
    iapply HΦ
    iexists Rd, T
    iframe HT Hback Hcap Hv Hkey
    icases Hr with (Hkv | ⟨Hdk, Hks, Hvs⟩)
    · ileft; iexact Hkv
    · iright
      iframe Hks Hvs
      iapply Hd $$ Hdk
  isplitr
  · iintro !> %hc; exact (hC hc).elim
  iintro !> %hc; exact (hC hc).elim

/-- `batchTxSpecG_weaken` for the batch transaction with its init clauses. -/
theorem isBatchTxG_weaken {BL : Loc → backend.RView → IProp GF} {SD SD' : IProp GF} (bt : GoInterfaceOk) (View : Qp → Bucket → IProp GF) (RT WT : IProp GF)
    (PutOk : Bucket → Puts → GoString → GoString → Prop) (Del Del' : GoString → IProp GF)
    (W Wi Dep : IProp GF) (Cmp Cmp' : Prop) (P : IProp GF) (HF : val → IProp GF)
    (Rb : GMap GoString backend.BktData → IProp GF) (Bt : GoInterfaceOk → (mvcc.Puts → IProp GF) → IProp GF)
    (MW MW' : backend.FkVals → backend.VData → IProp GF) (HN : DFrac → IProp GF) (hC : ¬ Cmp') :
    isBatchTxG (GF := GF) bt View RT WT PutOk Del W Wi Dep Cmp P HF Rb Bt MW HN (BL := BL) (SD := SD) ∗
      □ (∀ k, Del k -∗ Del' k) ⊢
    isBatchTxG bt View RT WT PutOk Del' W Wi Dep Cmp' P HF Rb Bt MW' HN (BL := BL) (SD := SD') := by
  iintro ⟨#H, #Hd⟩
  iunfold isBatchTxG at H
  iunfold isBatchTxG
  icases H with ⟨%Locked, %LockedO, #Hs, #Hi, #Hbt⟩
  iexists Locked, LockedO
  iframe Hi Hbt
  iapply batchTxSpecG_weaken (SD := SD) (SD' := SD') bt View RT WT PutOk Del Del' W Dep Cmp Cmp' Locked P HF Rb MW MW' HN hC
  isplitl
  · iexact Hs
  iintro !>
  iexact Hd

/-- Changing the allowed deletions preserves the same visitor and the
same physical bucket. Only the evidence for missing keys changes. -/
theorem keyWalkTx_map (rt : GoInterfaceOk) (RT RO : IProp GF) (View : Qp → Bucket → IProp GF)
    (Del Del' : GoString → IProp GF) :
    keyWalkTx rt RT RO View Del ∗ □ (∀ m m', snapThin m m' Del -∗ ◇ snapThin m m' Del') ⊢
      keyWalkTx rt RT RO View Del' := by
  iintro ⟨#H, #Hd⟩
  iunfold keyWalkTx at H
  iunfold keyWalkTx
  iintro !> %Φ !> Hpre HΦ
  iapply H $$ Hpre
  inext
  iintro ⟨%Tok, %RD, Htok, Ho, #Hback, ⟨%es, #Hwalk, #Hv⟩, #HRU⟩
  iapply HΦ
  iexists Tok, RD
  iframe Htok Ho Hback HRU
  iexists es
  iframe Hwalk
  iunfold keyWalkView at Hv
  iunfold keyWalkView
  iintro !> %q %m Hpair
  icases Hv $$ %q %m Hpair with ⟨Ht, Hm, %phys, Hth, %He⟩
  iframe Ht Hm
  iexists phys
  isplitl [Hth]
  · imod Hth
    iapply Hd $$ %m %phys Hth
  ipureintro; exact He

/-- **The contract without compaction** (review round 14's F7; R4-4 with R5-3): a backend contract
with compaction over `Del` is one without compaction (`¬ Cmp'`) over any `Del'` that `Del` implies,
at any safe-range slots and right (`SR'`, `SRh'`, `MW'`: they occur only under `⌜Cmp⌝`). -/
theorem isKeyBackendG_weaken {BL : Loc → backend.RView → IProp GF} {RO : IProp GF} (b : GoInterface) (View : Qp → Bucket → IProp GF) (RT WT NC : IProp GF)
    (PutOk : Bucket → Puts → GoString → GoString → Prop) (Del Del' : GoString → IProp GF)
    (W Wi Dep : IProp GF) (Cmp Cmp' : Prop) (P : IProp GF) (HF : val → IProp GF)
    (Req : IProp GF → (backend.Data → IProp GF) → IProp GF) (Syn : backend.Data → IProp GF) (Rb : GMap GoString backend.BktData → IProp GF)
    (Bt : GoInterfaceOk → (mvcc.Puts → IProp GF) → IProp GF) (SR SRh : IProp GF) (MW : backend.FkVals → backend.VData → IProp GF) (SR' SRh' : IProp GF) (MW' : backend.FkVals → backend.VData → IProp GF) (HN : DFrac → IProp GF) (hC : ¬ Cmp') :
    isKeyBackendG (GF := GF) b View RT WT NC PutOk Del W Wi Dep Cmp P HF Req Syn Rb Bt SR SRh MW HN RO (BL := BL) ∗
      □ (∀ k, Del k -∗ Del' k) ⊢
    isKeyBackendG b View RT WT NC PutOk Del' W Wi Dep Cmp' P HF Req Syn Rb Bt SR' SRh' MW' HN RO (BL := BL) := by
  iintro ⟨#H, #Hd⟩
  iunfold isKeyBackendG at H
  iunfold isKeyBackendG
  icases H with ⟨%bi, %Hbi, #Hcrt, #Hrt, #Hbt, #Hfc, #Hsz, #Hszu, #Hwk, -, #Hbare⟩
  iexists bi
  iframe Hfc Hsz Hszu Hbare
  isplitr
  · ipureintro; exact Hbi
  isplitr
  · iintro !> %q %m %Φ !> Hpre HΦ
    iapply Hcrt $$ %q %m Hpre
    inext
    iintro %rt ⟨Hv, %L, HL, #Hs⟩
    iapply HΦ
    iframe Hv
    iexists L
    iframe HL
    iapply keyReadSnap_monoDel
    isplitl
    · iexact Hs
    iintro !>
    iexact Hd
  isplitr
  · iintro !> %q %m %Φ !> Hpre HΦ
    iapply Hrt $$ %q %m Hpre
    inext
    iintro %rt ⟨Hv, %L, HL, #Hs⟩
    iapply HΦ
    iframe Hv
    iexists L
    iframe HL
    iapply keyReadSnap_monoDel
    isplitl
    · iexact Hs
    iintro !>
    iexact Hd
  isplitr
  · iintro !> %Φ !> Hpre HΦ
    iapply Hbt $$ Hpre
    inext
    iintro %bt #Hb
    iapply HΦ
    iapply isBatchTxG_weaken bt View RT WT PutOk Del Del' W Wi Dep Cmp Cmp' P HF Rb Bt MW MW' HN hC
    isplitl
    · iexact Hb
    iintro !>
    iexact Hd
  isplitr
  · iintro !> %Φ !> Hpre HΦ
    iapply Hwk $$ Hpre
    inext
    iintro %rt #Hw
    iapply HΦ
    iapply keyWalkTx_map rt RT RO View Del Del'
    isplitl
    · iexact Hw
    iintro !> %m %phys Hth
    imodintro
    iapply snapThin_mono m phys Del Del' $$ [$Hth]
    iintro !>
    iexact Hd
  iintro !> %hc; exact (hC hc).elim

/-- **The old bridge's law** (`isKeyBackendG_weaken` with no deletable key: the backend's
`dlNoDel`, review round 14's F7). -/
theorem isKeyBackendG_weaken_noDel {BL : Loc → backend.RView → IProp GF} {RO : IProp GF} (b : GoInterface) (View : Qp → Bucket → IProp GF)
    (RT WT NC : IProp GF) (PutOk : Bucket → Puts → GoString → GoString → Prop)
    (Del Del' : GoString → IProp GF) (W Wi Dep : IProp GF) (Cmp Cmp' : Prop) (P : IProp GF)
    (HF : val → IProp GF) (Req : IProp GF → (backend.Data → IProp GF) → IProp GF) (Syn : backend.Data → IProp GF)
    (Rb : GMap GoString backend.BktData → IProp GF) (Bt : GoInterfaceOk → (mvcc.Puts → IProp GF) → IProp GF)
    (SR SRh : IProp GF) (MW : backend.FkVals → backend.VData → IProp GF) (SR' SRh' : IProp GF) (MW' : backend.FkVals → backend.VData → IProp GF) (HN : DFrac → IProp GF) (hC : ¬ Cmp') :
    isKeyBackendG (GF := GF) b View RT WT NC PutOk Del W Wi Dep Cmp P HF Req Syn Rb Bt SR SRh MW HN RO (BL := BL) ∗
      □ (∀ k, Del k -∗ False) ⊢
    isKeyBackendG b View RT WT NC PutOk Del' W Wi Dep Cmp' P HF Req Syn Rb Bt SR' SRh' MW' HN RO (BL := BL) := by
  iintro ⟨#H, #Hd⟩
  iapply isKeyBackendG_weaken b View RT WT NC PutOk Del Del' W Wi Dep Cmp Cmp' P HF Req Syn Rb Bt
    SR SRh MW SR' SRh' MW' HN hC
  isplitl
  · iexact H
  iintro !> %k Hk
  iexfalso
  iapply Hd $$ Hk

/-! ### Equivalent deletable keys, up to `◇` (`isKeyBackendG_congrDel`) -/

/-- `◇` out of a wand with a pure premise. -/
theorem except0_pure_wand (φ : Prop) (Q : IProp GF) : (⌜φ⌝ -∗ ◇ Q) ⊢ ◇ (⌜φ⌝ -∗ Q) := by
  by_cases h : φ
  · iintro H
    ihave HQ := H $$ []
    · ipureintro; exact h
    imod HQ
    imodintro
    iintro -
    iexact HQ
  · iintro -
    imodintro
    iintro %hφ
    exact (h hφ).elim

/-- A thinned snapshot over `Del` is one over `Del'` up to `◇` when each `Del k` gives `◇ Del' k`. -/
theorem snapThin_congr (m m' : Bucket) (Del Del' : GoString → IProp GF) :
    snapThin (GF := GF) m m' Del ∗ □ (∀ k, Del k -∗ ◇ Del' k) ⊢ ◇ snapThin m m' Del' := by
  iintro ⟨Hs, #Hd⟩
  iunfold snapThin at Hs
  iunfold snapThin
  icases Hs with ⟨%Hsub, #Hdel⟩
  ihave H3 : ◇ □ (∀ k v, ⌜m.lookup k = some v ∧ m'.lookup k = none⌝ -∗ Del' k) $$ []
  · iapply except0_intuitionistically
    iintro !>
    iapply except0_forall.2
    iintro %k
    iapply except0_forall.2
    iintro %v
    iapply except0_pure_wand
    iintro %h
    iapply Hd
    iapply Hdel $$ %k %v %h
  imod H3
  imodintro
  isplitr
  · ipureintro; exact Hsub
  iexact H3

/-- `keyReadSnap_monoDel` up to `◇`. -/
theorem keyReadSnap_congrDel (View : Qp → Bucket → IProp GF) (RT NC : IProp GF)
    (Del Del' : GoString → IProp GF) (rng : Bool) (rt : GoInterfaceOk) (m : Bucket) (L : IProp GF) :
    keyReadSnap (GF := GF) View RT NC Del rng rt m L ∗ □ (∀ k, Del k -∗ ◇ Del' k) ⊢
      keyReadSnap View RT NC Del' rng rt m L := by
  iintro ⟨#H, #Hd⟩
  iunfold keyReadSnap at H
  iunfold keyReadSnap
  iintro !> %q %Φ !> Hpre HΦ
  iapply wp_fupd
  iapply H $$ %q Hpre
  inext
  iintro ⟨Hv, %m', %Rd, %Tok, Htok, #Hl, #Hth⟩
  ihave Hth' := snapThin_congr m m' Del Del' $$ [$Hth]
  · iintro !>; iexact Hd
  imod Hth'
  imodintro
  iapply HΦ
  iframe Hv
  iexists m', Rd, Tok
  iframe Htok Hl Hth'

/-- A batch transaction over `Del` is one over any `Del'` that each `Del k` gives up to `◇`, and that
gives `Del k` back where the compaction deletes (`Cmp`; review round 17). -/
theorem batchTxSpecG_congrDel {BL : Loc → backend.RView → IProp GF} {SD : IProp GF} (bt : GoInterfaceOk) (View : Qp → Bucket → IProp GF)
    (RT WT : IProp GF) (PutOk : Bucket → Puts → GoString → GoString → Prop)
    (Del Del' : GoString → IProp GF) (W Dep : IProp GF) (Cmp : Prop) (Locked : Puts → IProp GF)
    (P : IProp GF) (HF : val → IProp GF) (Rb : GMap GoString backend.BktData → IProp GF)
    (MW : backend.FkVals → backend.VData → IProp GF) (HN : DFrac → IProp GF) :
    batchTxSpecG (GF := GF) bt View RT WT PutOk Del W Dep Cmp Locked P HF Rb MW HN (BL := BL) (SD := SD) ∗
      □ (∀ k, Del k -∗ ◇ Del' k) ∗ □ (⌜Cmp⌝ -∗ ∀ k, Del' k -∗ Del k) ⊢
    batchTxSpecG bt View RT WT PutOk Del' W Dep Cmp Locked P HF Rb MW HN (BL := BL) (SD := SD) := by
  iintro ⟨#H, #Hf, #Hb⟩
  iunfold batchTxSpecG at H
  iunfold batchTxSpecG
  icases H with ⟨#H1, #H2, #H3, #H4, #H5, #H6, #H7, #H8, #H9, #H10⟩
  iframe H1 H2 H3 H4 H6 H8 H9 H10
  isplitr
  · iintro !> %l %q %m %b %key %k %dq %Φ !> Hpre HΦ
    iapply wp_fupd
    iapply H5 $$ %l %q %m %b %key %k %dq Hpre
    inext
    iintro %ks %vs ⟨%Rd, %T, HT, Hback, #Hcap, Hv, Hkey, Hr⟩
    icases Hr with (Hkv | ⟨Hdk, Hks, Hvs⟩)
    · imodintro
      iapply HΦ
      iexists Rd, T
      iframe HT Hback Hcap Hv Hkey
      ileft; iexact Hkv
    · ihave Hdk' := Hf $$ Hdk
      imod Hdk'
      imodintro
      iapply HΦ
      iexists Rd, T
      iframe HT Hback Hcap Hv Hkey
      iright
      iframe Hks Hvs Hdk'
  iintro !> %hc %q %m %b %lo %hi %klo %khi %limit %dqlo %dqhi %w0 %X0 %hl %Φ !> Hpre HΦ
  iapply wp_fupd
  iapply H7 $$ %hc %q %m %b %lo %hi %klo %khi %limit %dqlo %dqhi %w0 %X0 %hl Hpre
  inext
  iintro %ks %vs ⟨Hv, Hlo, Hhi, HMW0, %m', %Rd, %U, HU, #Hth, %Hph, #Hc1, #Hc2, Hpv, #Hdel, #Hmp,
    #Hul⟩
  ihave Hth' := snapThin_congr m m' Del Del' $$ [$Hth]
  · iintro !>; iexact Hf
  imod Hth'
  imodintro
  iapply HΦ
  iframe Hv Hlo Hhi HMW0
  iexists m', Rd, U
  iframe HU Hth' Hc1 Hc2 Hpv Hmp Hul
  isplitr
  · ipureintro; exact Hph
  iintro !> %key %k %n %w %X %Ψ !> ⟨HK, HU, HDk, #HRd, %Hm, Hmw⟩ HΨ
  iapply Hdel $$ %key %k %n %w %X [HK HU HDk Hmw] HΨ
  iframe HK HU HRd Hmw
  isplitl [HDk]
  · iapply Hb $$ [] HDk
    ipureintro; exact hc
  ipureintro; exact Hm

/-- `batchTxSpecG_congrDel` for the batch transaction with its init clauses. -/
theorem isBatchTxG_congrDel {BL : Loc → backend.RView → IProp GF} {SD : IProp GF} (bt : GoInterfaceOk) (View : Qp → Bucket → IProp GF) (RT WT : IProp GF)
    (PutOk : Bucket → Puts → GoString → GoString → Prop) (Del Del' : GoString → IProp GF)
    (W Wi Dep : IProp GF) (Cmp : Prop) (P : IProp GF) (HF : val → IProp GF)
    (Rb : GMap GoString backend.BktData → IProp GF) (Bt : GoInterfaceOk → (mvcc.Puts → IProp GF) → IProp GF)
    (MW : backend.FkVals → backend.VData → IProp GF) (HN : DFrac → IProp GF) :
    isBatchTxG (GF := GF) bt View RT WT PutOk Del W Wi Dep Cmp P HF Rb Bt MW HN (BL := BL) (SD := SD) ∗
      □ (∀ k, Del k -∗ ◇ Del' k) ∗ □ (⌜Cmp⌝ -∗ ∀ k, Del' k -∗ Del k) ⊢
    isBatchTxG bt View RT WT PutOk Del' W Wi Dep Cmp P HF Rb Bt MW HN (BL := BL) (SD := SD) := by
  iintro ⟨#H, #Hf, #Hb⟩
  iunfold isBatchTxG at H
  iunfold isBatchTxG
  icases H with ⟨%Locked, %LockedO, #Hs, #Hi, #Hbt⟩
  iexists Locked, LockedO
  iframe Hi Hbt
  iapply batchTxSpecG_congrDel (SD := SD) bt View RT WT PutOk Del Del' W Dep Cmp Locked P HF Rb MW HN
  iframe Hs Hf Hb

/-- **The store's deletable keys through the backend's registration** (review round 1's F7; the
Draft's `isKeyBackendG_congrDel.stmt`): a contract over `Del` is one over any `Del'` that each
`Del k` gives up to `◇` (what readers are told of a missing key), and that gives `Del k` back where
the compaction deletes (`Cmp`: the job's delete takes `Del'`). Review round 17's repair: not an
equivalence, whose backward direction `◇ Del' k ⊢ Del k` the backend's registration (a saved
predicate, `bkDel`) cannot meet against the store's `delKey`. -/
theorem isKeyBackendG_congrDel {BL : Loc → backend.RView → IProp GF} {RO : IProp GF} (b : GoInterface) (View : Qp → Bucket → IProp GF)
    (RT WT NC : IProp GF) (PutOk : Bucket → Puts → GoString → GoString → Prop)
    (Del Del' : GoString → IProp GF) (W Wi Dep : IProp GF) (Cmp : Prop) (P : IProp GF)
    (HF : val → IProp GF) (Req : IProp GF → (backend.Data → IProp GF) → IProp GF) (Syn : backend.Data → IProp GF)
    (Rb : GMap GoString backend.BktData → IProp GF) (Bt : GoInterfaceOk → (mvcc.Puts → IProp GF) → IProp GF)
    (SR SRh : IProp GF) (MW : backend.FkVals → backend.VData → IProp GF) (HN : DFrac → IProp GF) :
    isKeyBackendG (GF := GF) b View RT WT NC PutOk Del W Wi Dep Cmp P HF Req Syn Rb Bt SR SRh MW HN RO (BL := BL) ∗
      □ (∀ k, Del k -∗ ◇ Del' k) ∗ □ (⌜Cmp⌝ -∗ ∀ k, Del' k -∗ Del k) ⊢
    isKeyBackendG b View RT WT NC PutOk Del' W Wi Dep Cmp P HF Req Syn Rb Bt SR SRh MW HN RO (BL := BL) := by
  iintro ⟨#H, #Hf, #Hb⟩
  iunfold isKeyBackendG at H
  iunfold isKeyBackendG
  icases H with ⟨%bi, %Hbi, #Hcrt, #Hrt, #Hbt, #Hfc, #Hsz, #Hszu, #Hwk, #Hcmp, #Hbare⟩
  iexists bi
  iframe Hfc Hsz Hszu Hcmp Hbare
  isplitr
  · ipureintro; exact Hbi
  isplitr
  · iintro !> %q %m %Φ !> Hpre HΦ
    iapply Hcrt $$ %q %m Hpre
    inext
    iintro %rt ⟨Hv, %L, HL, #Hs⟩
    iapply HΦ
    iframe Hv
    iexists L
    iframe HL
    iapply keyReadSnap_congrDel
    isplitl
    · iexact Hs
    iintro !>
    iexact Hf
  isplitr
  · iintro !> %q %m %Φ !> Hpre HΦ
    iapply Hrt $$ %q %m Hpre
    inext
    iintro %rt ⟨Hv, %L, HL, #Hs⟩
    iapply HΦ
    iframe Hv
    iexists L
    iframe HL
    iapply keyReadSnap_congrDel
    isplitl
    · iexact Hs
    iintro !>
    iexact Hf
  isplitr
  · iintro !> %Φ !> Hpre HΦ
    iapply Hbt $$ Hpre
    inext
    iintro %bt #Hb'
    iapply HΦ
    iapply isBatchTxG_congrDel bt View RT WT PutOk Del Del' W Wi Dep Cmp P HF Rb Bt MW HN
    iframe Hb' Hf Hb
  iintro !> %Φ !> Hpre HΦ
  iapply Hwk $$ Hpre
  inext
  iintro %rt #Hw
  iapply HΦ
  iapply keyWalkTx_map rt RT RO View Del Del'
  isplitl
  · iexact Hw
  iintro !> %m %phys Hth
  iapply snapThin_congr m phys Del Del' $$ [$Hth]
  iintro !>
  iexact Hf

end laws

end mvcc
end EtcdGrove
end Perennial
