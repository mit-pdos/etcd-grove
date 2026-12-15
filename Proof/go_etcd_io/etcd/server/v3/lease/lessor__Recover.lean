/-
Proof of `Spec/go_etcd_io/etcd/server/v3/lease/lessor__Recover.lean`. Lean-first (no Rocq
counterpart); until the lease-expiry plan's S1 (2026-11-04) an axiom at the trust boundary.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.lease.lessor__Recover
public import Spec.go_etcd_io.etcd.server.v3.lease.lessor__initAndRecover
public import Proof.go_etcd_io.etcd.server.v3.lease.LessorRecoverLemmas
public import Proof.go_etcd_io.etcd.server.v3.lease.NotifCell
public import Proof.go_etcd_io.etcd.server.v3.lease.LessorTimeTie

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.lease lease

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.Assumptions]

abbrev lease.lessor.Recover.specDomain (D : Option (IProp GF)) : Prop :=
  ∀ (lp : Loc) (γl : GName) (oldbe : Loc) (d : mvcc.KBReal) (W Pk : IProp GF) (qo : Qp)
    (S : GoString → Prop) (r : GMap GoString backend.BktData) (rd rd0 : GoFunc) (L : List w64)
    (I : GMap go_etcd_io.etcd.server.v3.lease.LeaseItem w64) (mono : Bool)
    (recs : List (w64 × w64 × w64)) (U : List w64) (reqOf : w64 → w64) (Lr : List w64) (ε : Nat)
    (Pr : GMap GoString backend.BktData → IProp GF),
  S go!"lease" → mvcc.leaseParams d.P →
  backend.bktEnts ((r.lookup go!"lease").getD ∅) = recs.map lease.leaseRecEnc →
  (mono = true → ∀ id ∈ L, id ∈ recs.map (·.1)) → (∀ id ∈ recs.map (·.1), id ∈ U → id ∈ L) →
  (∀ x ∈ recs, sint.Z (reqOf x.1) ≤ sint.Z x.2.1) → Lr.Perm (recs.map (·.1)) →
  (∀ x ∈ recs, x.2.2 = W64 0) → (∀ x ∈ recs, sint.Z x.2.1 ≤ 946080000) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease ∗
      lease.lessorInv lp γl ∗ lease.lessorCfg lp ∗ lease.lessorModeIs γl mono ∗
      (if recs = [] then iprop(True) else lease.leaseEver γl U) ∗
      □ ([∗list] x ∈ recs, ⌜x.1 ∉ U⌝ ∨ lease.leaseReqIs γl x.1 (reqOf x.1)) ∗
      □ (∀ (id tr : w64), ⌜(id, tr) ∈ recs.map (fun x => (x.1, x.2.1))⌝ -∗ ∀ mt : w64,
        lease.lF go!"minLeaseTTL" lp ↦□ mt -∗ lease.ttlRec γl id (sint.Z (lease.grantTTL mt tr))) ∗
      lease.lessorBeOn lp oldbe ∗ lease.leaseOwn γl L I ∗ lease.domainIn D γl L Lr True ∗
      lease.rdOwn γl rd0 ∗ □ ([∗list] id ∈ recs.map (·.1), lease.leaseGranted γl id) ∗
      backend.isBackend d.γB d.P W Pk d.be Pr ∗ backend.bOpen d.γB qo ∗ ownToks d.γB.wb 2 ∗
      backend.rbPart d.γB S r ∗ lease.epochHalf γl ε ∗ lease.epochEnded γl ε ∗
      backend.rbUpdS Pr S r (r.insert go!"lease" ((r.lookup go!"lease").getD ∅)) }}
    (App (App (Val (lp @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.lease.lessor.ty @!!
      go!"Recover")) (Val #(interface.mkOk
        (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #d.be)))
      (Val #rd))
  {{ RET #(); lease.lessorBeOn lp d.be ∗ lease.leaseOwn γl Lr ∅ ∗
      (if recs = [] then iprop(True) else lease.leaseEver γl (U ++ recs.map (·.1))) ∗
      □ ([∗list] x ∈ recs, lease.leaseReqIs γl x.1 (reqOf x.1)) ∗
      lease.domainOut D γl Lr ∗ lease.rdOwn γl rd ∗
      backend.bOpen d.γB qo ∗ lease.epochHalf γl ε ∗
      backend.rbOwnIn d.γB S (r.insert go!"lease" ((r.lookup go!"lease").getD ∅)) ∗
      ∃ (i : Nat) (ls : List Loc) (mt : w64), ⌜ls.length = recs.length⌝ ∗
        lease.lF go!"minLeaseTTL" lp ↦□ mt ∗
        lease.lessorAt γl i (lease.recMap (recs.zip ls), ∅, lease.recTTLs mt recs) }}

theorem lease.lessor.Recover.wp_proofDomain (D : Option (IProp GF))
    (hIR : lease.lessor.initAndRecover.spec (GF := GF) (hG := hG)) :
    lease.lessor.Recover.specDomain (GF := GF) (hG := hG) D := by
  intro lp γl oldbe d W Pk qo S r rd rd0 L I mono recs U reqOf Lr ε Pr hS hLp hrecs hmono hU hrq hLr hrem0 hcap
  wp_start as ⟨#Hinv, #Hcfg, #Hmode, HUo, #Hrq, #HTtl, Hbo, Hown, Hrvk, Hro, #Hgr, #HB, Ho, Htoks, Hrb, Heh, #Hee, HU⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hinv' := Hinv
  iunfold lessorInv at Hinv'
  icases Hinv' with ⟨%Hlp, #Hpin, #Hmu, #Hrd⟩
  ihave #Hcfg' := Hcfg
  iunfold lessorCfg at Hcfg'
  icases Hcfg' with ⟨%mt, %cpp, %cl, %ci, %lg, %rr, #Hmt, -, -, -, -, -, -, -, -⟩
  (try wp_auto)
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply sync.RWMutex.wp_Lock_guard $$ [$Hmu] as ⟨Hlk, HR⟩
  iunfold lessorMu at HR
  icases HR with ⟨%lm, %im, %M, %I', %rd1, %L', Hlm, HM, Him, HI, Hrdf, Ha, Hg, %HL, #Hsz, #Hls,
    Hx, Hhist⟩
  iunfold leaseOwn at Hown; iunfold leaseOwnW at Hown
  icases Hown with ⟨Hown, Hcls⟩
  ihave %Hag := leaseFrag_agree γl _ _ _ _ $$ [$Hown $Hg]
  subst Hag
  iunfold lessorExtra at Hx
  icases Hx with ⟨%dc, %np, %h, %hx, %bl, Hdc, Hnp, Hnot, Hh, Hhq, Hcp, Hmold, Hbl, Hdt, #Hstr, Htm⟩
  imod (notif_wopen lp γl np ⊤ (fun _ _ => CoPset.mem_full)) $$ [$Hnp $Hnot] with ⟨Hnp, Hnot, Hntk⟩
  iunfold leaseClosers at Hcls
  icases Hcls with ⟨%lp', %γga, %γcl, %C, %im0, #Hp, %HC, Him0, HI0, -, -, Hcs, Hch⟩
  -- `le.b`, `le.rd`, `le.itemMap`: the two halves made whole
  iunfold lessorBeOn at Hbo
  icases ptsto_halves_combine _ _ _ $$ [Hbo Hbl] with ⟨-, Hb⟩
  · iframe
  iunfold rdOwn at Hro
  icases Hro with ⟨%lp2, #Hpin2, Hro⟩
  ihave %Hlp2 := lessorPin_agree γl lp lp2 $$ [$Hpin $Hpin2]
  subst Hlp2
  icases ptsto_halves_combine _ _ _ $$ [Hro Hrdf] with ⟨-, Hrdw⟩
  · iframe
  ihave #Hpin3 : lessorPin γl lp' $$ []
  · iunfold lessorPin; iexists γga, γcl; iexact Hp
  ihave %Hlp3 := lessorPin_agree γl lp lp' $$ [$Hpin $Hpin3]
  subst Hlp3
  icases ptsto_halves_combine _ _ _ $$ [Him0 Him] with ⟨-, Himw⟩
  · iframe
  (try wp_auto)
  -- fresh `leaseMap` and `itemMap`
  wp_apply (wp_map_make1 (V := Loc) LeaseID.ty (go.GoType.PointerType Lease.ty)) as %lm' HM'
  (try wp_auto)
  wp_apply (wp_map_make1 (V := w64) LeaseItem.ty LeaseID.ty) as %im' HI'
  (try wp_auto)
  -- `le.initAndRecover()`
  have hS' : S mvcc.leaseName := hS
  have hrecs' : backend.bktEnts ((r.lookup mvcc.leaseName).getD ∅) = recs.map leaseRecEnc := hrecs
  ihave HU : backend.rbUpdS Pr S r (r.insert mvcc.leaseName ((r.lookup mvcc.leaseName).getD ∅)) $$ [HU]
  · rw [show mvcc.leaseName = (go!"lease" : GoString) from rfl]; iexact HU
  wp_apply (hIR lp lm' np h hx mt d.γB d.P W Pk d.be qo S r recs Pr hS' hLp hrecs')
    $$ [$Hpkg $Hb $Hlm $HM' $Hmt $Hnp $Hnot $Hh $Hhq $HB $Ho $Htoks $Hrb $HU]
    as ⟨%ls, %h', %hx', %Hlen, Hb, Hlm, HM', Hrl, #Hr, Hnp, Hnot, Hh, Hhq, Ho, Hrb⟩
  (try wp_auto)
  -- the ghost step: the recovered leases in place of the old ones
  have hfst : (recs.zip ls).map Prod.fst = recs := List.map_fst_zip (by omega)
  have hids : (recs.zip ls).map (·.1.1) = recs.map (·.1) := by
    calc (recs.zip ls).map (·.1.1) = ((recs.zip ls).map Prod.fst).map (·.1) := by
          rw [List.map_map]; rfl
      _ = recs.map (·.1) := by rw [hfst]
  have hnd : ((recs.zip ls).map (·.1.1)).Nodup := by
    rw [hids]; exact leaseRecs_nodup _ recs hrecs
  have hmono' : mono = true → ∀ id ∈ L, id ∈ (recs.zip ls).map (·.1.1) := by
    rw [hids]; exact hmono
  ihave #Hgr' : iprop([∗list] id ∈ (recs.zip ls).map (·.1.1), leaseGranted (GF := GF) γl id) $$ []
  · rw [hids]; iexact Hgr
  icases ptsto_halves_split _ _ $$ Himw with ⟨Himw, Himw'⟩
  icases ownMap_halves_split im' (∅ : GMap LeaseItem w64) $$ HI' with ⟨HI', HI''⟩
  iapply fupd_wp
  ihave HUo : iprop(⌜recs.zip ls = []⌝ ∨ leaseEver (GF := GF) γl U) $$ [HUo]
  · by_cases hr : recs = []
    · ileft; ipureintro; rw [hr]; rfl
    · irevert HUo; rw [if_neg hr]; iintro HUo
      iright; iexact HUo
  ihave #Hrq' : iprop([∗list] id ∈ (recs.zip ls).map (·.1.1),
      ⌜id ∉ U⌝ ∨ leaseReqIs (GF := GF) γl id (reqOf id)) $$ []
  · rw [hids, BigSepL.bigSepL_map (fun x : w64 × w64 × w64 => x.1)
      (Φ := fun _ id => iprop(⌜id ∉ U⌝ ∨ leaseReqIs (GF := GF) γl id (reqOf id)))]
    iexact Hrq
  -- (#90 pg76, S8c's (B)) the recovered leases' TTL records, from `Recover.spec`'s wand at the lessor's minimum
  ihave #HttlRs : iprop(□ (∀ p : (w64 × w64 × w64) × Loc, ⌜p ∈ recs.zip ls⌝ -∗
      ttlRec (GF := GF) γl p.1.1 (sint.Z (grantTTL mt p.1.2.1)))) $$ []
  · iintro !> %p %hp
    have hmem : (p.1.1, p.1.2.1) ∈ recs.map (fun x => (x.1, x.2.1)) :=
      List.mem_map.2 ⟨p.1, (List.of_mem_zip hp).1, rfl⟩
    iapply HTtl $$ %(p.1.1) %(p.1.2.1) %hmem %mt Hmt
  ihave ⟨Hrvk, HstepD⟩ := domainIn_ok D γl L Lr (show True from trivial) $$ Hrvk
  ihave HstepD : domainStep γl ((recs.zip ls).map (·.1.1)) ⊤ (domainPost D γl) $$ [HstepD]
  · rw [hids]
    iunfold domainStep at HstepD; iunfold domainStep
    iintro %γr %hs %σ %h
    iapply HstepD $$ %γr %hs %σ
    ipureintro; exact fun id => hLr.mem_iff.trans (h id)
  imod closers_recover γl lp lp L M C I I' mono mt (recs.zip ls) im' γga γcl ⊤
      (fun _ _ => CoPset.mem_full) HL hnd hmono' U (by rw [hids]; exact hU) reqOf
      (fun p hp => hrq p.1 (List.of_mem_zip hp).1) (fun p hp => hrem0 p.1 (List.of_mem_zip hp).1)
    (domainPost D γl) $$ [$HstepD $Hrd $Hmode $HUo $Hrq' $Ha $Hg $Hown $Hp $Hcs $Hch $Hhist $Hrvk $Himw' $HI'' $Hgr' $HttlRs $Hrl]
    with ⟨Ha, Hg, Hown, Hrvk, HdoneD, Hhist, #Hlos, Hmetas, HUo, #HrqOut, #Httls, %i, #Hat⟩
  -- (#90 r38) the recovered leases' TTLs in `ttlInv` (the records' in the cap, `hcap`)
  ihave #Htts := lessorTtls_rec lp mt (recs.zip ls) hnd (fun p hp => hcap p.1 (List.of_mem_zip hp).1) $$ [$Httls $Hmt]
  -- (S2–S4, Q-S7) the live set in the caller's order
  have hLr' : Lr.Perm ((recs.zip ls).map (·.1.1)) := by rw [hids]; exact hLr
  imod lessor_live_perm γl lp _ Lr _ ∅ hLr' $$ [$Ha $Hg $Hown $Hrvk] with ⟨Ha, Hg, Hown, Hrvk⟩
  ihave HUo : iprop(if recs = [] then iprop(True)
      else leaseEver (GF := GF) γl (U ++ (recs.zip ls).map (·.1.1))) $$ [HUo]
  · by_cases hr : recs = []
    · rw [if_pos hr]; itrivial
    · rw [if_neg hr]
      icases HUo with (%Hx | HUo)
      · have := congrArg List.length Hx
        rw [List.length_zip, Hlen, Nat.min_self] at this
        exact absurd (List.length_eq_zero_iff.1 this) hr
      · iexact HUo
  imodintro
  ihave #Hsz' : ⧖ (GMap.size (recMap (recs.zip ls))) $$ []
  · iapply (preceipt_mono (GF := GF) (m := GMap.size (recMap (recs.zip ls)))
      (n := recs.length) ?_) $$ Hr
    have := recMap_size (recs.zip ls)
    rw [List.length_zip] at this
    omega
  icases ptsto_halves_split _ _ $$ Hb with ⟨Hb, Hbl⟩
  icases ptsto_halves_split _ _ $$ Hrdw with ⟨Hrdw, Hrdf⟩
  imod (notif_wclose lp γl np ⊤ (fun _ _ => CoPset.mem_full)) $$ [$Hnp $Hnot $Hntk] with ⟨Hnp, Hnot⟩
  -- (milestone 2d) the old leases' expiry records go, the recovered leases' are made
  -- (#90 r36) not primary: the epoch ended (`lessorTimeMuT_ended`), then the records under the ties
  ihave ⟨⟨Htm, Heh, -⟩, %hdcn⟩ := BI.persistent_entails_left (lessorTimeMuT_ended (GF := GF) γl M dc ε)
    $$ [$Htm $Heh $Hee]
  subst hdcn
  imod (lessorTimeMuT_recover (GF := GF) γl _ (recMap (recs.zip ls))) $$ [$Htm $Hmold $Hmetas] with ⟨Htm, Hmetas⟩
  ihave Hx : lessorExtra lp γl (recMap (recs.zip ls)) 1 $$ [Hdc Hnp Hnot Hh Hhq Hcp Hmetas Hbl Hdt Htm]
  · iunfold lessorExtra; iexists chan.nil, np, h', hx', _
    icases Hstr with ⟨#Hsr, #Hmtt, -⟩
    iframe; iframe Hsr Hmtt Htts
  wp_apply sync.RWMutex.wp_Unlock_guard $$ [$Hlk Hlm HM' Himw HI' Hrdf Ha Hg Hx Hhist]
  · iframe #
    inext
    iunfold lessorMu
    iexists lm', im', recMap (recs.zip ls), ∅, rd, Lr
    iframe
    iframe Hsz' Hlos
    ipureintro; intro x; rw [hLr'.mem_iff]; exact (recMap_isSome _ x).symm
  (try wp_auto)
  ihave #HrqR : iprop([∗list] x ∈ recs, leaseReqIs (GF := GF) γl x.1 (reqOf x.1)) $$ []
  · rw [← BigSepL.bigSepL_map (fun x : w64 × w64 × w64 => x.1)
      (Φ := fun _ id => leaseReqIs (GF := GF) γl id (reqOf id)), ← hids]
    iexact HrqOut
  iapply HΦ
  rw [← hids]
  iunfold domainOut
  iframe HdoneD Hown Hrvk Ho HUo HrqR
  isplitl [Hb]
  · iunfold lessorBeOn; iexact Hb
  isplitl [Hrdw]
  · iunfold rdOwn; iexists lp; iframe Hpin Hrdw
  isplitl [Heh]
  · iexact Heh
  isplitl [Hrb]
  · rw [show (go!"lease" : GoString) = mvcc.leaseName from rfl]; iexact Hrb
  iexists i, ls, mt
  iframe Hmt
  isplitr
  · ipureintro; exact Hlen
  have hσ : recSnap mt (recs.zip ls) = (recMap (recs.zip ls), ∅, recTTLs mt recs) := by
    unfold recSnap; rw [hfst]
  rw [← hσ]
  iexact Hat

theorem lease.lessor.Recover.wp_proof
    (hIR : lease.lessor.initAndRecover.spec (GF := GF) (hG := hG)) :
    lease.lessor.Recover.spec (GF := GF) (hG := hG) :=
  lease.lessor.Recover.wp_proofDomain none hIR

end proof

end EtcdGrove
end Perennial
