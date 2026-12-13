/-
**`newLessor`'s ghost step** (prove-ps2-newlessor5, 2026-11-21): from the fresh lessor's fields (the
struct literal's, the leases `initAndRecover` made), every ghost name the lessor's predicates mention,
`le.mu` made (`init_RWMutex`, at `lessorMu_fractional`), the channels' idioms (`expiredC` a bag of
`lessorExpiredC`'s payloads, `stopC` a close-once channel, `doneC` a broadcast channel). What
`newLessor`'s proof calls once, between `initAndRecover` and `go le.runLoop()`. Lean-first.

`newLessor_alloc_at` (F2's P-L1, 2026-11-26; `notes/specs-only/ledger.md`, "2026-11-26:
`lessorAbsentStays_dist.law`") makes the lessor at a name `γl` the caller chose, from half of `γl`'s ghost
map's authority at `∅` and the slot `lessorSlot γl` holding the other half: it opens the slot, joins the
halves, inserts the lessor's two keys, and closes the slot with the history law (`lessorHistOk_of_rdInv`)
and a pin. `newLessor_alloc` (a fresh name) allocates the name and the slot and calls it.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.lease.NewLessorGhost
public import Proof.go_etcd_io.etcd.server.v3.lease.LessorMuFrac
public import Proof.go_etcd_io.etcd.server.v3.lease.LessorBackend
public import Proof.go_etcd_io.etcd.server.v3.lease.LessorSlot
public import Proof.go_etcd_io.etcd.server.v3.lease.LessorTimeTie

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace lease

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.lease

section alloc
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.Assumptions]

/-- **Every id the guard holds of is granted** (`leaseGranted`). -/
theorem granted_of_guard (γl : GName) (GA : w64 → IProp GF) :
    ∀ L : List w64, lessorGuard (GF := GF) γl GA ∗ □ ([∗list] id ∈ L, GA id) ⊢
      □ [∗list] id ∈ L, leaseGranted γl id
  | [] => by
    iintro ⟨-, -⟩
    imodintro; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2; itrivial
  | x :: L => by
    iintro ⟨#Hg, #Hl⟩
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Hl with ⟨#Hx, #Hl⟩
    ihave #Hrest := granted_of_guard γl GA L $$ [$Hg $Hl]
    imodintro
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).2
    iframe Hrest
    iunfold leaseGranted
    iexists GA; iframe Hg Hx

/-- **The lessor at `lp`, its ghost state allocated at the caller's name `γl`** (see the file header):
the lessor's fields after `initAndRecover` (the recovered leases `recs.zip ls`, the minimum TTL `mt`),
the channels, the grant guard of the records' ids, half of `γl`'s authority at `∅` and its slot; the
lessor's predicates at `γl`, its lock's `actualMaxReaders` reader slots, the expiry loop's token and
`doneC`'s close right. -/
theorem newLessor_alloc_at (γl : GName) (lp lm im np : Loc) (h : GoSlice) (hx : List (Loc × w64)) (b : GoInterface)
    (mt : w64) (ec sc dc : GoChan) (γec γsc γdc : ChanNames) (GA : w64 → IProp GF) (mono : Bool)
    (recs : List (w64 × w64 × w64)) (ls : List Loc) (reqOf : w64 → w64) (Lr : List w64)
    (Wl : GName → List w64 → Nat → IProp GF) (Wlp : GName → w64 → Nat → IProp GF) (Wlg : GName → w64 → Nat → Rat → IProp GF)
    (Wt : GName → w64 → Int → IProp GF) (Ws : GName → Nat → IProp GF)
    (Ψ : Nat × List w64 → IProp GF) (a0 : Nat)
    (hlp : lp ≠ null) (hlen : ls.length = recs.length) (hnd : (recs.map (·.1)).Nodup)
    (hrq : ∀ x ∈ recs, sint.Z (reqOf x.1) ≤ sint.Z x.2.1) (hLr : Lr.Perm (recs.map (·.1)))
    (hrem : ∀ x ∈ recs, x.2.2 = W64 0) (hcap : ∀ x ∈ recs, sint.Z x.2.1 ≤ 946080000) (hmt1 : 1 ≤ sint.Z mt)
    (s : w64) :
    (ghostMapAuth γl (1 : Qp).half (∅ : GMap Bool LessorGV) ∗ lessorSlot γl) ∗
    lF go!"mu" lp ↦ (zero_val _root_.Perennial.sync.RWMutex) ∗
      lF go!"demotec" lp ↦ (chan.nil : GoChan) ∗
      lF go!"leaseMap" lp ↦ lm ∗ lm ↦$ recMap (recs.zip ls) ∗
      lF go!"itemMap" lp ↦ im ∗ im ↦$ (∅ : GMap LeaseItem w64) ∗
      lF go!"rd" lp ↦ func.nil ∗ lF go!"cp" lp ↦ func.nil ∗ lF go!"b" lp ↦ b ∗
      lF go!"leaseExpiredNotifier" lp ↦ np ∗ notifierAt np 1 ∗
      lF go!"leaseCheckpointHeap" lp ↦ h ∗ queueAt h hx 1 ∗
      lF go!"expiredC" lp ↦□ ec ∗ isChan ec γec GoSlice ∗ ownChan γec GoSlice (ChanState.Buffered []) ∗
      lF go!"stopC" lp ↦□ sc ∗ isChan sc γsc Unit ∗ ownChan γsc Unit ChanState.Idle ∗
      lF go!"doneC" lp ↦□ dc ∗ isChan dc γdc Unit ∗ ownChan γdc Unit ChanState.Idle ∗
      ([∗list] p ∈ recs.zip ls, recLease mt p.1 p.2) ∗ ⧖ recs.length ∗
      □ ([∗list] id ∈ recs.map (·.1), GA id) ∗ globalAddr _root_.Perennial.time.startNano ↦□ s ∗
      lF go!"minLeaseTTL" lp ↦□ mt ∗
      □ (∀ (γl' : GName) (id tr : w64), ⌜(id, tr) ∈ recs.map (fun x => (x.1, x.2.1))⌝ -∗
        Wt γl' id (sint.Z (grantTTL mt tr))) ∗ □ Ψ (a0, recs.map (·.1)) ⊢
    |={⊤}=> lessorInv lp γl ∗ lessorModeIs γl mono ∗ lessorExpiredC lp GA ∗
      lessorGuard γl GA ∗
      ([∗list] _x ∈ List.replicate (Int.toNat sync.rwmutex.actualMaxReaders) (), lessorRd lp γl) ∗
      leaseOwn γl Lr ∅ ∗ lessorWinTie γl [] ∗ leaseEver γl (recs.map (·.1)) ∗ leaseRevokers γl Lr ∗
      rdOwn γl func.nil ∗ lF go!"b" lp ↦{DFrac.own (1 : Qp).half} b ∗ lessorStopTok lp ∗
      lessorStopRecv lp ∗ □ ([∗list] x ∈ recs, leaseReqIs γl x.1 (reqOf x.1)) ∗
      lessorAt γl 0 (recMap (recs.zip ls), ∅, recTTLs mt recs) ∗ notifRTok γl ∗ lessorPoolAuth γl ∗
      ownBroadcastChan dc γdc iprop(True) .Pending ∗
      epochHalf γl 0 ∗ epochEnded γl 0 ∗ lessorTimePins γl Wl Wlp Wlg ∗ lessorTtlPin γl Wt ∗ lessorStartPin γl Ws ∗
      ltOwn γl [(0, a0, recs.map (·.1))] ∗ ltPsiPin γl Ψ := by
  iintro ⟨⟨Hhalf, #Hslot⟩, Hmu, Hdem, Hlm, HM, Him, HI, Hrd, Hcp, Hb, Hnf, Hnot, Hh, Hhq, #Hecf, #Hec, Heco,
    #Hscf, #Hsc, Hsco, #Hdcf, #Hdc, Hdco, Hrl, #Hr, #HGA, #Hsn, #Hmt, #HWt, #HΨ⟩
  -- the recovered leases, as `xs`
  have hfst : (recs.zip ls).map Prod.fst = recs := List.map_fst_zip (by omega)
  have hids : (recs.zip ls).map (·.1.1) = recs.map (·.1) := by
    calc (recs.zip ls).map (·.1.1) = ((recs.zip ls).map Prod.fst).map (·.1) := by
          rw [List.map_map]; rfl
      _ = recs.map (·.1) := by rw [hfst]
  have hndx : ((recs.zip ls).map (·.1.1)).Nodup := by rw [hids]; exact hnd
  have hrqx : ∀ p ∈ recs.zip ls, sint.Z (reqOf p.1.1) ≤ sint.Z p.1.2.1 :=
    fun p hp => hrq p.1 (List.of_mem_zip hp).1
  -- the item sets' map: the recovered leases registered
  imod (ghost_map_alloc_empty (GF := GF) (K := Loc) (V := GMap LeaseItem Unit)) with ⟨%γS, HSa⟩
  ihave Hids0 : iprop([∗map] l ↦ _S ∈ (∅ : GMap Loc (GMap LeaseItem Unit)),
      ∃ id : w64, lsF go!"ID" l ↦□ id) $$ []
  · iapply (BigSepM.bigSepM_empty (PROP := IProp GF)).2; itrivial
  imod recs_register γS mt (recs.zip ls) ∅ $$ [$HSa $Hids0 $Hrl]
    with ⟨%Sm, ⟨-, %H2, %H3, %H4⟩, HSa, #Hids, #Httls, Hregs⟩
  have hSm : ∀ (l : Loc) (S : GMap LeaseItem Unit), Sm.lookup l = some S →
      l ∈ (recs.zip ls).map (·.2) ∧ S = ∅ := fun l S hS => by
    rcases H2 l S hS with h | h
    · simp at h
    · exact h
  have hSm2 : ∀ p ∈ recs.zip ls, Sm.lookup p.2 = some ∅ := fun p hp => (H3 p hp).2
  -- (lease timing stage B) the time ghost's names: the epoch at `0`, no history, no seal, `0` ended, no start,
  -- the saved predicates
  imod (mono_nat_own_alloc (GF := GF) 0) with ⟨%γep, Hep, -⟩
  imod (ghost_map_alloc_empty (GF := GF) (K := w64) (V := GName)) with ⟨%γxh, Hxh⟩
  imod (ghost_map_alloc_empty (GF := GF) (K := w64 × Nat × Nat) (V := XEntry)) with ⟨%γsl, Hsl⟩
  imod (ghost_map_alloc_empty (GF := GF) (K := Nat) (V := Unit)) with ⟨%γee, Hee⟩
  imod (ghost_map_insert_persist (GF := GF) (m := (∅ : GMap Nat Unit)) 0 () rfl) $$ Hee with ⟨Hee, #Hee0⟩
  imod (ghost_map_alloc_empty (GF := GF) (K := Nat) (V := Rat × Int × Int)) with ⟨%γes, Hes⟩
  imod (saved_pred_alloc (GF := GF) (wvPred Wl Wlp Wlg) DFrac.discard trivial) with ⟨%γwv, #Hwv⟩
  -- (milestone 2d) the expiry map, empty: the recovered leases' records are made with `le.mu`'s resource
  imod (ghost_map_alloc_empty (GF := GF) (K := w64) (V := w64 × w64)) with ⟨%γxe, Hxe⟩
  -- (the seal freeze) nothing frozen; the time invariant's half (the other, `le.mu`'s, goes with `lessorTimeMuT`
  -- once it replaces `lessorTimeMu` in `lessorMu`: until then dropped)
  imod (dghostVar_alloc (GF := GF) (none : Option w64)) with ⟨%γfz, Hfz⟩
  -- (#90 pg58/pg65, S8c's (B)) the TTL pin (`ttlRec`), at the caller's `Wt` (ledger pg53)
  imod (saved_pred_alloc (GF := GF) (fun a : GName × w64 × Int => Wt a.1 a.2.1 a.2.2) DFrac.discard trivial)
    with ⟨%γwt, #HwtP⟩
  -- (#90 pg86, W4) the start pin (`lessorWs`), at the caller's `Ws`
  imod (saved_pred_alloc (GF := GF) (fun a : GName × Nat => Ws a.1 a.2) DFrac.discard trivial)
    with ⟨%γws, #HwsP⟩
  -- (#90 keepAliveOnce LT) the lease-map tie: the certificate predicate `Ψ` saved, the anchors at the first
  -- snapshot's `[(0, a0, D0)]`; the caller's half (`ltOwn`) and `Ψ`'s handle (`ltPsiPin`); the lock's half into
  -- `lessorMu` (`lessorLtMu`, LT A1)
  imod (saved_pred_alloc (GF := GF) Ψ DFrac.discard trivial) with ⟨%γψ, #HψP⟩
  imod (mono_list_own_alloc (GF := GF) ([(0, a0, recs.map (·.1))] : List LtAnc)) with ⟨%γan, Han, -⟩
  icases ((monoListAuthOwn_fractional (GF := GF) γan ([(0, a0, recs.map (·.1))] : List LtAnc)).fractional
      (1 : Qp).half (1 : Qp).half).1 $$ [Han] with ⟨HltA, HltL⟩
  · rw [Qp.half_add_half]; iexact Han
  have hfzh := dghostVar_split (GF := GF) γfz (none : Option w64) (DFrac.own (1 : Qp).half)
    (DFrac.own (1 : Qp).half)
  rw [DFrac.op_own, Qp.half_add_half] at hfzh
  icases hfzh $$ Hfz with ⟨Hfz, Hfz2⟩
  icases ((monoNatAuthOwn_fractional (GF := GF) γep 0).fractional (1 : Qp).half (1 : Qp).half).1 $$ [Hep]
    with ⟨Hep1, Hep2⟩
  · rw [Qp.half_add_half]; iexact Hep
  -- (#90 r11) the starts' authority, halved likewise
  icases ((ghostMapAuth_fractional (GF := GF) γes (∅ : GMap Nat (Rat × Int × Int))).fractional (1 : Qp).half
      (1 : Qp).half).1 $$ [Hes] with ⟨Hes, Hes2⟩
  · rw [Qp.half_add_half]; iexact Hes
  -- (#90 r23) the primacy elements' authority, halved likewise
  icases ((ghostMapAuth_fractional (GF := GF) γee ((∅ : GMap Nat Unit).insert 0 ())).fractional (1 : Qp).half
      (1 : Qp).half).1 $$ [Hee] with ⟨Hee, Hee2⟩
  · rw [Qp.half_add_half]; iexact Hee
  -- (milestone 2e) the histories' names' authority, halved between the time invariant and `le.mu`
  icases ((ghostMapAuth_fractional (GF := GF) γxh (∅ : GMap w64 GName)).fractional (1 : Qp).half
      (1 : Qp).half).1 $$ [Hxh] with ⟨Hxh, Hxh2⟩
  · rw [Qp.half_add_half]; iexact Hxh
  -- the readers' names and invariant
  icases ptsto_halves_split _ _ $$ Hnf with ⟨Hnf1, Hnf2⟩
  imod lessor_rd_alloc lp np mt (recs.zip ls) mono reqOf γS Sm ⟨γep, γxh, γsl, γee, γes, γwv, γxe, γfz, γwt, γws, γan, γψ⟩ hndx H4 hSm
      hSm2 hrqx
    $$ [$HSa $Hids $Httls $Hnf2 $Hnot]
    with ⟨%γr, ⟨%HγS, %Hmono, %Hγt⟩, Hrinv, #Hninv, #Hdinv, Hho, Hhm, #Hidx, HSo, HUo, #HQe, Hwo, Hwt,
      Hdm, Hx, Hy, Hlpa, Hls⟩
  subst HγS
  -- the grant guard, the closers' map, the lessor's ghost map
  imod (saved_pred_alloc (GF := GF) GA DFrac.discard trivial) with ⟨%γga, #Hga⟩
  imod (ghost_map_alloc (GF := GF) (recMap (recs.zip ls))) with ⟨%γcl, Hcla, Hcle⟩
  -- the slot: the member's half at `∅` excludes the published case (its pin); the halves joined
  ihave #Hsi := Hslot
  iunfold lessorSlot at Hsi
  iinv Hsi with Hsb Hsclose
  icases Hsb with (>Hh2 | Hpub)
  rotate_left
  · icases Hpub with ⟨-, >Hp'⟩
    icases Hp' with ⟨%γr', #Hp'⟩
    iexfalso
    iapply lessorPinR_not_empty γl γr' (1 : Qp).half
    iframe Hhalf Hp'
  ihave Hla : iprop(ghostMapAuth (GF := GF) γl 1 (∅ : GMap Bool LessorGV)) $$ [Hhalf Hh2]
  · iapply (ghostMapAuth_halves γl (∅ : GMap Bool LessorGV)).2; iframe Hhalf Hh2
  -- the lessor's two keys
  imod (ghost_map_insert (GF := GF) (m := (∅ : GMap Bool LessorGV)) false
    (Sum.inl (lp, γga, γcl, γr) : LessorGV) rfl) $$ Hla with ⟨Hla, Hlf⟩
  have h1 : ((∅ : GMap Bool LessorGV).insert false (Sum.inl (lp, γga, γcl, γr))).lookup true = none := by
    rw [GMap.lookup_insert_ne _ _ (by decide)]; rfl
  imod (ghost_map_insert (GF := GF) true (Sum.inr Lr : LessorGV) h1) $$ Hla with ⟨Hla, Hlt⟩
  ihave Hla : iprop(ghostMapAuth (GF := GF) γl 1 (lessorGhost lp γga γcl γr Lr)) $$ [Hla]
  · unfold lessorGhost; iexact Hla
  imod (ghostMapElem_persist false γl _ _) $$ Hlf with #Hpin
  ihave #HpinA : lessorPinAll (GF := GF) γl lp γga γcl γr $$ []
  · iunfold lessorPinAll; iexact Hpin
  ihave #HpinG : lessorPinG (GF := GF) γl lp γga γcl $$ []
  · iunfold lessorPinG; iexists γr; iexact HpinA
  ihave #HpinR : lessorPinR (GF := GF) γl γr $$ []
  · iunfold lessorPinR; iexists lp, γga, γcl; iexact HpinA
  ihave #HpinL : lessorPin (GF := GF) γl lp $$ []
  · iunfold lessorPin; iexists γga, γcl; iexact HpinG
  -- (lease-timing) the lessor's reader pool, made empty: `lessorRdPool_init` stocks it
  have hhalves := dghostVar_split (GF := GF) (lrnStock γr) false (DFrac.own (1 : Qp).half)
    (DFrac.own (1 : Qp).half)
  rw [DFrac.op_own, Qp.half_add_half] at hhalves
  icases hhalves $$ Hls with ⟨Hls1, Hls2⟩
  imod inv_alloc lessorPoolN _ (lessorPoolBody (GF := GF) (lrnPool γr) (lrnStock γr) (lessorRdOf γl))
    $$ [Hlpa Hls1] with #HlpInv
  · inext
    iunfold lessorPoolBody
    iexists 0, 0
    iframe Hlpa
    isplitr
    · iapply levelToks_zero 0
    isplitr
    · simp only [List.replicate]
      iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2; itrivial
    iright; iexact Hls1
  -- (lease timing stage B) the time invariant: no history, no seal, `0` ended, no start
  imod inv_alloc lessorTimeN _ (lessorTimeInv (GF := GF) γl (lrnTime γr)) $$ [Hxh Hsl Hee Hes Hfz] with #HtInv
  · inext
    iunfold lessorTimeInv
    rw [Hγt]
    iexists ∅, ∅, (∅ : GMap Nat Unit).insert 0 (), ∅, none
    iframe Hxh Hsl Hee Hes Hfz
    isplitr
    · iapply (BigSepM.bigSepM_empty (PROP := IProp GF)).2; itrivial
    isplitr
    · ipureintro; intro k x hk; simp at hk
    isplitr
    · iapply (BigSepM.bigSepM_empty (PROP := IProp GF)).2; itrivial
    iapply (BigSepM.bigSepM_empty (PROP := IProp GF)).2; itrivial
  ihave #HpinT : lessorPinT (GF := GF) γl ⟨γep, γxh, γsl, γee, γes, γwv, γxe, γfz, γwt, γws, γan, γψ⟩ $$ []
  · iunfold lessorPinT; iexists γr; iframe HpinR; ipureintro; exact Hγt
  -- (#90 pg76, S8c's (B)) the recovered leases' TTL records, from the caller's wand through the pin; then the
  -- readers' invariant, at `γl`
  ihave #HtPin : lessorTtlPin (GF := GF) γl Wt $$ []
  · iunfold lessorTtlPin; iexists ⟨γep, γxh, γsl, γee, γes, γwv, γxe, γfz, γwt, γws, γan, γψ⟩; iframe HpinT HwtP
  ihave #HttlRs : iprop([∗list] p ∈ recs.zip ls, ttlRec (GF := GF) γl p.1.1 (sint.Z (grantTTL mt p.1.2.1))) $$ []
  · iapply (BigSepL.bigSepL_impl (PROP := IProp GF)) $$ Httls
    iintro !> %k %p %hk -
    have hmem : (p.1.1, p.1.2.1) ∈ recs.map (fun x => (x.1, x.2.1)) :=
      List.mem_map.2 ⟨p.1, (List.of_mem_zip (List.mem_of_getElem? hk)).1, rfl⟩
    iapply ttlRec_of_pin γl Wt
    iframe HtPin
    imodintro
    iapply HWt $$ %γl %(p.1.1) %(p.1.2.1) %hmem
  imod Hrinv $$ %γl %(⊤ \ ↑lessorSlotN) HttlRs with #Hrinv
  ihave #Hrdinv : lessorRdInv (GF := GF) γl $$ []
  · iunfold lessorRdInv; iexists γr; iframe HpinR Hrinv HtInv; iexists (lessorRdOf (GF := GF) γl); iexact HlpInv
  ihave #Hguard : lessorGuard (GF := GF) γl GA $$ []
  · iunfold lessorGuard; iexists lp, γga, γcl; iframe HpinG Hga
  -- the slot closed with the history law
  ihave #Hhist := lessorHistOk_of_rdInv γl $$ Hrdinv
  imod Hsclose $$ [] with -
  · inext; iright; iframe Hhist; iexists γr; iexact HpinR
  icases ((ghostMapElem_fractional (GF := GF) true γl (Sum.inr Lr : LessorGV)).fractional
    (1 : Qp).half (1 : Qp).half).1 $$ [Hlt] with ⟨Hlt1, Hlt2⟩
  · rw [Qp.half_add_half]; iexact Hlt
  -- the leases' locks
  imod recover_locks_all γl γr mt ⊤ (recs.zip ls) (fun p hp => hrem p.1 (List.of_mem_zip hp).1) $$ [$Hrdinv $HpinR $Hregs] with Hd
  ihave Hd : iprop([∗list] p ∈ recs.zip ls, iprop(lsF go!"ttl" p.2 ↦□ grantTTL mt p.1.2.1 ∗
      recCore γl p.1.1 p.2)) $$ [Hd]
  · iunfold recDone at Hd; iexact Hd
  icases (BigSepL.bigSepL_sep_eqv (PROP := IProp GF)).1 $$ Hd with ⟨-, Hd⟩
  ihave Hd := (recMap_bigSepM (fun id l => recCore (GF := GF) γl id l) (recs.zip ls) hndx).2 $$ Hd
  ihave Hcle : iprop([∗map] id ↦ l ∈ recMap (recs.zip ls), iprop(
      ghostMapElem (GF := GF) γcl id (DFrac.own (1 : Qp).half) l ∗
      ghostMapElem γcl id (DFrac.own (1 : Qp).half) l)) $$ [Hcle]
  · iapply BigSepM.bigSepM_impl $$ Hcle
    iintro !> %k %v %_ He
    iapply ((ghostMapElem_fractional (GF := GF) k γcl v).fractional (1 : Qp).half (1 : Qp).half).1
    rw [Qp.half_add_half]; iexact He
  ihave Hall : iprop([∗map] id ↦ l ∈ recMap (recs.zip ls), iprop(closerAt (GF := GF) γl γcl ∅ id l ∗
      ((ghostMapElem γcl id (DFrac.own (1 : Qp).half) l ∗
        ∃ c : GoChan, lsF go!"revokec" l ↦□ c ∗ revokeCloser c) ∗
      (isLeaseObj γl l ∗ leaseMeta0 id l 1)))) $$ [Hd Hcle]
  · ihave ⟨Hn1, Hn2⟩ : iprop(([∗map] id ↦ l ∈ recMap (recs.zip ls),
          ghostMapElem (GF := GF) γcl id (DFrac.own (1 : Qp).half) l) ∗
        [∗map] id ↦ l ∈ recMap (recs.zip ls), ghostMapElem (GF := GF) γcl id (DFrac.own (1 : Qp).half) l)
        $$ [Hcle]
    · rw [← BigSepM.bigSepM_sep_eq]; iexact Hcle
    ihave H : iprop([∗map] id ↦ l ∈ recMap (recs.zip ls), iprop(recCore (GF := GF) γl id l ∗
        ghostMapElem (GF := GF) γcl id (DFrac.own (1 : Qp).half) l ∗
          ghostMapElem γcl id (DFrac.own (1 : Qp).half) l)) $$ [Hd Hn1 Hn2]
    · rw [BigSepM.bigSepM_sep_eq, BigSepM.bigSepM_sep_eq]; iframe
    iapply BigSepM.bigSepM_impl $$ H
    iintro !> %k %v %_ ⟨Hc, He1, He2⟩
    iunfold recCore at Hc
    icases Hc with ⟨#Hlo, Hm, Hio, Hmu1, Hrc⟩
    iunfold closerAt
    iframe
    iexact Hlo
  ihave ⟨Hcls, Hall⟩ : iprop(([∗map] id ↦ l ∈ recMap (recs.zip ls), closerAt (GF := GF) γl γcl ∅ id l) ∗
      [∗map] id ↦ l ∈ recMap (recs.zip ls),
        iprop((ghostMapElem (GF := GF) γcl id (DFrac.own (1 : Qp).half) l ∗
          ∃ c : GoChan, lsF go!"revokec" l ↦□ c ∗ revokeCloser c) ∗
        (isLeaseObj γl l ∗ leaseMeta0 id l 1))) $$ [Hall]
  · rw [← BigSepM.bigSepM_sep_eq]; iexact Hall
  ihave ⟨Hrv, Hall⟩ : iprop(([∗map] id ↦ l ∈ recMap (recs.zip ls),
      iprop(ghostMapElem (GF := GF) γcl id (DFrac.own (1 : Qp).half) l ∗
        ∃ c : GoChan, lsF go!"revokec" l ↦□ c ∗ revokeCloser c)) ∗
      [∗map] id ↦ l ∈ recMap (recs.zip ls), iprop(isLeaseObj (GF := GF) γl l ∗ leaseMeta0 id l 1))
      $$ [Hall]
  · rw [← BigSepM.bigSepM_sep_eq]; iexact Hall
  ihave ⟨#Hlos, Hmetas⟩ : iprop(([∗map] _id ↦ l ∈ recMap (recs.zip ls), isLeaseObj (GF := GF) γl l) ∗
      [∗map] id ↦ l ∈ recMap (recs.zip ls), leaseMeta0 (GF := GF) id l 1) $$ [Hall]
  · rw [← BigSepM.bigSepM_sep_eq]; iexact Hall
  -- the live set's membership, the grants
  have hmem : ∀ id : w64, id ∈ Lr ↔ ((recMap (recs.zip ls)).lookup id).isSome := fun id => by
    rw [hLr.mem_iff, recMap_isSome, hids]
  ihave #Hgr0 := granted_of_guard γl GA (recs.map (·.1)) $$ [$Hguard $HGA]
  ihave #Hgr : iprop([∗list] id ∈ Lr, leaseGranted (GF := GF) γl id) $$ []
  · iapply (BigSepL.bigSepL_perm (PROP := IProp GF) (Φ := fun id => leaseGranted (GF := GF) γl id)
      hLr).2
    iexact Hgr0
  have hlast : [recSnap mt (recs.zip ls)].getLast? =
      some (recMap (recs.zip ls), ∅, recTTLs mt ((recs.zip ls).map Prod.fst)) := rfl
  -- the lock's resource
  icases ptsto_halves_split _ _ $$ Him with ⟨Him1, Him2⟩
  icases ownMap_halves_split im (∅ : GMap LeaseItem w64) $$ HI with ⟨HI1, HI2⟩
  icases ptsto_halves_split _ _ $$ Hrd with ⟨Hrd1, Hrd2⟩
  icases ptsto_halves_split _ _ $$ Hb with ⟨Hb1, Hb2⟩
  -- `stopC`
  imod (token_alloc (GF := GF)) with ⟨%γt, Ht⟩
  imod (inv_alloc onceChanN ⊤ (onceChanInv (GF := GF) γsc γt)) $$ [Hsco] with #Hsci
  · inext; iunfold onceChanInv; iexists .Idle; dsimp only; iframe Hsco
  ihave #Honce : onceRecv (GF := GF) sc γt $$ []
  · iunfold onceRecv; iexists γsc; iframe Hsc Hsci
  ihave #Hstr : lessorStopRecv (GF := GF) lp $$ []
  · iunfold lessorStopRecv; iexists sc, γt; iframe Hscf Honce
  ihave #Hsz : ⧖ (GMap.size (recMap (recs.zip ls))) $$ []
  · iapply (preceipt_mono (GF := GF) (m := GMap.size (recMap (recs.zip ls)))
      (n := recs.length) ?_) $$ Hr
    have := recMap_size (recs.zip ls)
    rw [List.length_zip] at this
    omega
  imod (lessorTimeMuT_alloc (GF := GF) γl ⟨γep, γxh, γsl, γee, γes, γwv, γxe, γfz, γwt, γws, γan, γψ⟩ (recMap (recs.zip ls)) s)
    $$ [$HpinT $Hep1 $Hxe $Hxh2 $Hes2 $Hee2 $Hee0 $Hfz2 $Hsn $Hmetas] with ⟨Htm, Hmetas⟩
  ihave Hmures : lessorMu (GF := GF) lp γl 1 $$ [Hlm HM Him1 HI1 Hrd1 Hla Hcla Hlt1 Hmetas Hdem Hnf1 Hx Hh
      Hhq Hcp Hb1 Hdm Hhm Htm HltL]
  · iunfold lessorMu
    iexists lm, im, recMap (recs.zip ls), ∅, func.nil, Lr
    iframe Hlm HM Him1 HI1 Hrd1 Hsz Hlos
    isplitl [Hla Hcla]
    · iunfold lessorAuth
      iexists γga, γcl, γr
      iframe Hla Hcla Hgr
    isplitl [Hlt1]
    · iunfold leaseFrag; iexact Hlt1
    isplitr
    · ipureintro; exact hmem
    isplitl [Hmetas Hdem Hnf1 Hx Hh Hhq Hcp Hb1 Hdm Htm]
    · iunfold lessorExtra
      iexists chan.nil, np, h, hx, b
      iframe Hdem Hnf1 Hh Hhq Hcp Hmetas Hb1 Hstr
      ihave #Hmtt := lessorMtTie_nil (GF := GF) lp
      iframe Hmtt
      -- (#90 r38) the recovered leases' TTLs in `ttlInv`
      ihave #Htts := lessorTtls_rec lp mt (recs.zip ls) hndx (fun p hp => hcap p.1 (List.of_mem_zip hp).1) hmt1
        $$ [$Httls $Hmt]
      iframe Htts
      isplitl [Hx]
      · iunfold notifShare; iexists γr; iframe HpinR Hx Hninv
      isplitl [Hdm]
      · iunfold demoteTie; iexists γr; iframe HpinR Hdm Hdinv
      iexact Htm
    iexists γr, [recSnap mt (recs.zip ls)]
    iframe HpinR Hhm
    isplitr
    · ipureintro; exact ⟨_, hlast⟩
    -- (LT A1) the lock's half of the anchors, the first anchor's tie and its certificate
    iunfold lessorLtMu
    iexists ⟨γep, γxh, γsl, γee, γes, γwv, γxe, γfz, γwt, γws, γan, γψ⟩, [(0, a0, recs.map (·.1))]
    iframe HpinT HltL
    isplitr
    · ipureintro
      exact ltOk_init (fun id => by
        show ((recMap (recs.zip ls)).lookup id).isSome ↔ _
        rw [recMap_isSome, hids])
    iapply BigSepL.bigSepL_singleton.2
    iunfold ltCert
    iapply (ltPsiPin_cert (GF := GF) γl Ψ)
    iframe HΨ
    iunfold ltPsiPin; iexists ⟨γep, γxh, γsl, γee, γes, γwv, γxe, γfz, γwt, γws, γan, γψ⟩; iframe HpinT HψP
  -- `le.mu`
  imod (sync.init_RWMutex (lessorMu (GF := GF) lp γl) (E := ⊤) (lF go!"mu" lp)) $$ [Hmures] Hmu
    with HmuRs
  · inext; iexact Hmures
  have hmax : sync.rwmutex.actualMaxReaders.toNat =
      (sync.rwmutex.actualMaxReaders.toNat - 1) + 1 := by
    rw [sync.rwmutex.actualMaxReaders_unseal]; decide
  ihave ⟨HmuRs, #HmuG⟩ : iprop(([∗list] _x ∈ List.replicate (Int.toNat sync.rwmutex.actualMaxReaders) (),
      sync.ownRWMutex (GF := GF) (lF go!"mu" lp) (lessorMu lp γl)) ∗
      sync.isRWMutexGuard (lF go!"mu" lp) (lessorMu lp γl)) $$ [HmuRs]
  · rw [hmax, List.replicate_succ]
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ HmuRs with ⟨HmuR, HmuRest⟩
    icases sync.ownRWMutex_guard _ _ $$ HmuR with ⟨HmuR, #HmuG⟩
    iframe HmuG
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).2
    iframe HmuR HmuRest
  -- `expiredC`, `doneC`
  imod (start_bag (fun ls => iprop(⌜¬ leasesNoExpiry⌝ ∗ expiredLeases GA ls)) (.Buffered []) ec γec trivial)
    $$ Hec Heco with #HecB
  imod alloc_broadcast_chan (E := ⊤) (iprop(True) : IProp GF) γdc dc $$ Hdc Hdco with Hpend
  icases ownBroadcastChan_open _ _ _ _ $$ Hpend with ⟨%γbi, #Hbi, Hpend⟩
  ihave #Hunk := ownBroadcastChan_close dc γdc iprop(True) Broadcast.Unknown γbi $$ [$Hbi]
  ihave Hpend := ownBroadcastChan_close dc γdc iprop(True) Broadcast.Pending γbi $$ [$Hbi $Hpend]
  imodintro
  iframe Hpend Hguard Hb2
  isplitr
  · iunfold lessorInv; iframe HpinL HmuG Hrdinv; ipureintro; exact hlp
  isplitr
  · iunfold lessorModeIs; iexists γr; iframe HpinR; ipureintro; exact Hmono
  isplitr
  · iunfold lessorExpiredC; iexists ec, γec; iframe Hecf HecB
  isplitl [HmuRs]
  · iunfold lessorRd; iexact HmuRs
  isplitl [Hlt2 Hcls Him2 HI2 Hho HSo Hwo]
  · iunfold leaseOwn; iunfold leaseOwnW
    isplitl [Hlt2]
    · iunfold leaseFrag; iexact Hlt2
    iunfold leaseClosers
    iexists lp, γga, γcl, recMap (recs.zip ls), im
    iframe HpinG Him2 HI2 Hcls
    isplitr
    · ipureintro; exact hmem
    isplitr
    · ipureintro; intro it x h; simp at h
    isplitr
    · ipureintro; exact itemCostLt_empty (receiptBound_pos (GF := GF))
    iexists γr, [recSnap mt (recs.zip ls)], Sm
    iframe HpinR Hho HSo
    isplitr
    · ipureintro; exact ⟨_, hlast⟩
    iunfold winOwn; iexists []; iframe Hwo; ipureintro; rfl
  isplitl [Hwt]
  · iunfold lessorWinTie; iexists γr; iframe HpinR Hwt
  isplitl [HUo]
  · iunfold leaseEver; iexists γr; iframe HpinR; rw [← hids]; iexact HUo
  isplitl [Hrv]
  · iunfold leaseRevokers
    iexists lp, γga, γcl, recMap (recs.zip ls)
    iframe HpinG Hrv
    ipureintro; exact hmem
  isplitl [Hrd2]
  · iunfold rdOwn; iexists lp; iframe HpinL Hrd2
  isplitl [Ht]
  · iunfold lessorStopTok; iexists sc, dc, γt, γdc; iframe Hscf Hdcf Honce Ht Hunk
  isplitr
  · iframe Hstr
  isplitr
  · imodintro
    rw [← BigSepL.bigSepL_map (fun x : w64 × w64 × w64 => x.1)
      (Φ := fun _ id => leaseReqIs (GF := GF) γl id (reqOf id)), ← hids]
    iapply (BigSepL.bigSepL_impl (PROP := IProp GF)) $$ HQe
    iintro !> %k %id %_ #He
    iunfold leaseReqIs; iexists γr; iframe HpinR He
  isplitr
  · iunfold lessorAt; iexists γr; iframe HpinR
    have hσ : recSnap mt (recs.zip ls) = (recMap (recs.zip ls), ∅, recTTLs mt recs) := by
      unfold recSnap; rw [hfst]
    rw [← hσ]; iexact Hidx
  isplitl [Hy]
  · iunfold notifRTok; iexists γr; iframe HpinR Hy
  isplitl [Hls2]
  · iunfold lessorPoolAuth; iexists γr; iframe HpinR HlpInv Hls2
  isplitl [Hep2]
  · iunfold epochHalf; iexists ⟨γep, γxh, γsl, γee, γes, γwv, γxe, γfz, γwt, γws, γan, γψ⟩; iframe HpinT Hep2
  isplitr
  · iunfold epochEnded; iexists ⟨γep, γxh, γsl, γee, γes, γwv, γxe, γfz, γwt, γws, γan, γψ⟩; iframe HpinT Hee0
  isplitr
  · iunfold lessorTimePins; iexists ⟨γep, γxh, γsl, γee, γes, γwv, γxe, γfz, γwt, γws, γan, γψ⟩; iframe HpinT Hwv
  isplitr
  · iexact HtPin
  isplitr
  · iunfold lessorStartPin; iexists ⟨γep, γxh, γsl, γee, γes, γwv, γxe, γfz, γwt, γws, γan, γψ⟩; iframe HpinT HwsP
  isplitl [HltA]
  · iunfold ltOwn; iexists ⟨γep, γxh, γsl, γee, γes, γwv, γxe, γfz, γwt, γws, γan, γψ⟩; iframe HpinT HltA
    isplitr
    · ipureintro; exact List.pairwise_singleton _ _
    iapply BigSepL.bigSepL_singleton.2
    iunfold ltCert
    iapply (ltPsiPin_cert (GF := GF) γl Ψ)
    iframe HΨ
    iunfold ltPsiPin; iexists ⟨γep, γxh, γsl, γee, γes, γwv, γxe, γfz, γwt, γws, γan, γψ⟩; iframe HpinT HψP
  iunfold ltPsiPin; iexists ⟨γep, γxh, γsl, γee, γes, γwv, γxe, γfz, γwt, γws, γan, γψ⟩; iframe HpinT HψP

/-- **The fresh lessor at `lp`, its ghost state allocated** (see the file header): the lessor's
fields after `initAndRecover` (the recovered leases `recs.zip ls`, the minimum TTL `mt`), the
channels, the grant guard of the records' ids; the lessor's predicates at a fresh `γl`, its lock's
`actualMaxReaders` reader slots, the expiry loop's token and `doneC`'s close right. -/
theorem newLessor_alloc (lp lm im np : Loc) (h : GoSlice) (hx : List (Loc × w64)) (b : GoInterface)
    (mt : w64) (ec sc dc : GoChan) (γec γsc γdc : ChanNames) (GA : w64 → IProp GF) (mono : Bool)
    (recs : List (w64 × w64 × w64)) (ls : List Loc) (reqOf : w64 → w64) (Lr : List w64)
    (Wl : GName → List w64 → Nat → IProp GF) (Wlp : GName → w64 → Nat → IProp GF) (Wlg : GName → w64 → Nat → Rat → IProp GF)
    (Wt : GName → w64 → Int → IProp GF) (Ws : GName → Nat → IProp GF)
    (Ψ : Nat × List w64 → IProp GF) (a0 : Nat)
    (hlp : lp ≠ null) (hlen : ls.length = recs.length) (hnd : (recs.map (·.1)).Nodup)
    (hrq : ∀ x ∈ recs, sint.Z (reqOf x.1) ≤ sint.Z x.2.1) (hLr : Lr.Perm (recs.map (·.1)))
    (hrem : ∀ x ∈ recs, x.2.2 = W64 0) (hcap : ∀ x ∈ recs, sint.Z x.2.1 ≤ 946080000) (hmt1 : 1 ≤ sint.Z mt)
    (s : w64) :
    lF go!"mu" lp ↦ (zero_val _root_.Perennial.sync.RWMutex) ∗
      lF go!"demotec" lp ↦ (chan.nil : GoChan) ∗
      lF go!"leaseMap" lp ↦ lm ∗ lm ↦$ recMap (recs.zip ls) ∗
      lF go!"itemMap" lp ↦ im ∗ im ↦$ (∅ : GMap LeaseItem w64) ∗
      lF go!"rd" lp ↦ func.nil ∗ lF go!"cp" lp ↦ func.nil ∗ lF go!"b" lp ↦ b ∗
      lF go!"leaseExpiredNotifier" lp ↦ np ∗ notifierAt np 1 ∗
      lF go!"leaseCheckpointHeap" lp ↦ h ∗ queueAt h hx 1 ∗
      lF go!"expiredC" lp ↦□ ec ∗ isChan ec γec GoSlice ∗ ownChan γec GoSlice (ChanState.Buffered []) ∗
      lF go!"stopC" lp ↦□ sc ∗ isChan sc γsc Unit ∗ ownChan γsc Unit ChanState.Idle ∗
      lF go!"doneC" lp ↦□ dc ∗ isChan dc γdc Unit ∗ ownChan γdc Unit ChanState.Idle ∗
      ([∗list] p ∈ recs.zip ls, recLease mt p.1 p.2) ∗ ⧖ recs.length ∗
      □ ([∗list] id ∈ recs.map (·.1), GA id) ∗ globalAddr _root_.Perennial.time.startNano ↦□ s ∗
      lF go!"minLeaseTTL" lp ↦□ mt ∗
      □ (∀ (γl' : GName) (id tr : w64), ⌜(id, tr) ∈ recs.map (fun x => (x.1, x.2.1))⌝ -∗
        Wt γl' id (sint.Z (grantTTL mt tr))) ∗ □ Ψ (a0, recs.map (·.1)) ⊢
    |={⊤}=> ∃ γl : GName, lessorInv lp γl ∗ lessorModeIs γl mono ∗ lessorExpiredC lp GA ∗
      lessorGuard γl GA ∗
      ([∗list] _x ∈ List.replicate (Int.toNat sync.rwmutex.actualMaxReaders) (), lessorRd lp γl) ∗
      leaseOwn γl Lr ∅ ∗ lessorWinTie γl [] ∗ leaseEver γl (recs.map (·.1)) ∗ leaseRevokers γl Lr ∗
      rdOwn γl func.nil ∗ lF go!"b" lp ↦{DFrac.own (1 : Qp).half} b ∗ lessorStopTok lp ∗
      lessorStopRecv lp ∗ □ ([∗list] x ∈ recs, leaseReqIs γl x.1 (reqOf x.1)) ∗
      lessorAt γl 0 (recMap (recs.zip ls), ∅, recTTLs mt recs) ∗ notifRTok γl ∗ lessorPoolAuth γl ∗
      ownBroadcastChan dc γdc iprop(True) .Pending ∗
      epochHalf γl 0 ∗ epochEnded γl 0 ∗ lessorTimePins γl Wl Wlp Wlg ∗ lessorTtlPin γl Wt ∗ lessorStartPin γl Ws ∗
      ltOwn γl [(0, a0, recs.map (·.1))] ∗ ltPsiPin γl Ψ := by
  iintro H
  imod (lessorSlot_alloc (GF := GF) ⊤ []) with ⟨%γl, -, Ha1, #Hslot⟩
  imod (newLessor_alloc_at γl lp lm im np h hx b mt ec sc dc γec γsc γdc GA mono recs ls reqOf Lr
    Wl Wlp Wlg Wt Ws Ψ a0 hlp hlen hnd hrq hLr hrem hcap hmt1 s) $$ [Ha1 H] with Hpost
  · isplitl [Ha1]
    · iframe Ha1 Hslot
    iexact H
  imodintro
  iexists γl
  iexact Hpost

end alloc

end lease
end EtcdGrove
end Perennial
