module

public import Proof.go_etcd_io.etcd.client.v3.experimental.recipes.QueueCalls
public import Spec.go_etcd_io.etcd.client.v3.WithFirstRev
public import Proof.go_etcd_io.etcd.client.v3.InvOpLemmas

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace recipes

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.client.v3.experimental.recipes go_etcd_io.etcd.api.v3
open concurrency

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [EM : EtcdModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.experimental.recipes.Assumptions]

theorem Queue.Dequeue.wp_proofQueue (hWFR : EtcdGrove.WithFirstRev.spec (GF := GF) (hG := hG))
    (hCFK : claimFirstKey.specQueue (GF := GF) (hG := hG))
    (hWPE : WaitPrefixEvents.specQueue (GF := GF) (hG := hG))
    (hDRK : deleteRevKey.specQueue (GF := GF) (hG := hG)) :
    Queue.Dequeue.specQueue (GF := GF) (hG := hG) := by
  intro q client kp lo
  iloeb as IH
  wp_start as ⟨Hlt, #Hq, #Hlo, %Hlo0⟩
  ihave #Hq' := Hq
  iunfold networkQueue at Hq'
  icases Hq' with ⟨#Hqc, #Hqx, #Hqk, %HkpB, #Hcl⟩
  have Hkp := HkpB.1
  iunfold queueClient at Hcl
  icases Hcl with ⟨⟨%kv, #Hkvf, #HGet, #Hkv⟩, #Hwatch, #Hone⟩
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #Hcc := _root_.Perennial.context.isClosedchanInit_of_init $$ Pctx
  -- A watch must start at a positive revision, even for a caller starting at zero.
  let floor := if 1 ≤ sint.Z lo then lo else W64 1
  have hf : 1 ≤ sint.Z floor ∧ sint.Z lo ≤ sint.Z floor := by
    have : sint.Z (W64 1) = 1 := by word
    unfold floor
    split <;> omega
  ihave #Hfloor : etcdReached (GF := GF) floor $$ []
  · unfold floor
    split
    · iexact Hlo
    · iexact Hone
  wp_auto
  ihave #Hcv : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  wp_apply hWFR $$ [$Hcv] as %osl ⟨#Hosl, -⟩
  (try wp_auto)
  ihave #Hopts := optsAt_res osl _ iprop(True) $$ Hosl
  iunfold isEtcdKVTodo at HGet
  ihave #HG := HGet $$ %kp %osl %(withTopM (W64 3) (W64 1)) %iprop(True) %floor
  obtain ⟨Ht, Hk, He, Hrev, Hser, -, -, Hl, Hc, -, Hf1, Hf2, Hf3, Hf4⟩ := firstRevOp_fields kp Hkp
  wp_apply HG $$ [Hlt] as %gresp %gerr ⟨Hlt, -, #Hgres, #Hmore⟩
  · (try iframe Hlt)
    iframe Hopts Hfloor
    ipureintro
    exact ⟨firstRevOp_not_panics, Ht, by
      simp [OpFull.getExact, op_simps] <;> (try split) <;> (try simp) <;> (try decide) <;> (try word),
      (by simp [op_simps] <;> (try split) <;> (try simp) <;> (try decide)),
      by simpa using topOp_size (W64 3) (W64 1) [] (optsKeep_nil _ _ _) (by omega)⟩
  iunfold kvGetResultR at Hgres
  icases Hgres with (%Hgne | ⟨%Hgnil, %R, #HgRev, #HRR, %HRle, Hgr⟩)
  · obtain ⟨e, rfl⟩ : ∃ e, gerr = GoInterface.ok e := by
      cases gerr with
      | nil => exact absurd rfl Hgne
      | ok e => exact ⟨e, rfl⟩
    wp_auto
    iapply HΦ
    iframe Hlt
    iright
    ipureintro; exact Hgne
  subst Hgnil
  have HRfloor := HRle.1 Hser
  have HRle' : sint.Z lo ≤ sint.Z R := by omega
  have HkP : (firstRevOp kp).isPrefixGet kp = false := by
    simp [OpFull.isPrefixGet, Hl, Hkp]
  rw [ite_eq_right (c := (firstRevOp kp).isPrefixGet kp = true) (by rw [HkP]; simp)]
  unfold getRespRange
  rw [ite_eq_left (show (firstRevOp kp).base.rev = W64 0 ∧
      KeyRangeUnder kp (firstRevOp kp).key (firstRevOp kp).base.rangeEnd from
    ⟨Hrev, by rw [Hk, He]; exact keyRangeUnder_prefix kp Hkp⟩)]
  icases Hgr with ⟨%s0, %gsl, %gps, %gkvs, #Hs0, %Hwf0, #Hgsl, #Hgps, #Hgkvs, %Hgok⟩
  -- the `More` flag, on the same state
  iunfold getRespMore at Hmore
  icases Hmore with (%Hmne | ⟨%R', %more, #HgRev', #HMore, Hm⟩)
  · exact absurd rfl Hmne
  ihave %HRR' := getRespRev_agree gresp R R' $$ [$HgRev $HgRev']
  subst HRR'
  rw [ite_eq_left (show (firstRevOp kp).base.rev = W64 0 ∧
      KeyRangeUnder kp (firstRevOp kp).key (firstRevOp kp).base.rangeEnd from
    ⟨Hrev, by rw [Hk, He]; exact keyRangeUnder_prefix kp Hkp⟩)]
  icases Hm with ⟨%s0', #Hs0', %Hmv⟩
  ihave %Hs00 := etcdState_agree R kp s0 s0' $$ [$Hs0 $Hs0']
  subst Hs00
  have Hmem := prefixGet_sel_mem kp (firstRevOp kp) s0 Hkp Hk He Hf1 Hf2 Hf3 Hf4
  obtain ⟨Hlen1, -, Hfirst, Hall⟩ := firstRevOp_kvs kp Hkp _ gkvs Hgok
  ihave %Hrevs := etcdState_revs R kp s0 $$ Hs0
  ihave %Hkeys := etcdState_keys R kp s0 $$ Hs0
  have Hgsub : ∀ v ∈ gkvs, v ∈ s0 ∧ kp <+: v.key := by
    intro v hv
    match gkvs, Hlen1, Hfirst, hv with
    | [w], _, Hfirst, hv =>
      have := List.mem_singleton.1 hv; subst this
      exact (Hmem v).1 (Hfirst v rfl).1
  -- `claimFirstKey(client.KV, resp.Kvs)`, knowing etcd reached `R`
  wp_auto
  wp_apply hCFK kv kp gsl gps gkvs R $$ [$Hlt $Hpkg $Hkv $HRR $Hgps $Hgkvs] as %p %cerr ⟨Hlt, Hcres⟩
  · ipureintro
    intro v hv
    obtain ⟨h1, h2⟩ := Hgsub v hv
    exact ⟨h2, by have := Hrevs v h1; have hk := Hkeys v h1; unfold etcdKeyMax at hk; word⟩
  icases Hcres with (⟨%Hcnil, %n, #Hcb, Hcase⟩ | %Hcne)
  rotate_left
  · obtain ⟨Hcne, rfl⟩ := Hcne
    obtain ⟨e, rfl⟩ : ∃ e, cerr = GoInterface.ok e := by
      cases cerr with
      | nil => exact absurd rfl Hcne
      | ok e => exact ⟨e, rfl⟩
    wp_auto
    iapply HΦ
    iframe Hlt
    iright
    ipureintro; exact Hcne
  subst Hcnil
  -- the claim's outcome: no item (each gone; a claimed item at a nil pointer counts as gone), or
  -- the get's one item, claimed by this call
  ihave Hcase2 : iprop((⌜p = null⌝ ∗ claimedBefore kp R gkvs gkvs.length) ∨
      (⌜p ≠ null⌝ ∗ ∃ (v : EtcdKv) (r : w64), ⌜gkvs = [v]⌝ ∗ kvValAt p v ∗ etcdReached r ∗
        revKeyDeleted kp v.key v.modRev r ∗ etcdRevToken r ∗ ⌜sint.Z R ≤ sint.Z r⌝)) $$ [Hcase]
  · icases Hcase with (%Hnull | ⟨%v, %r, %Hpv, #Hpkv, #Hr, #Hdel, Htok, %HRr⟩)
    · obtain ⟨rfl, rfl⟩ := Hnull
      ileft
      iframe Hcb
      ipureintro; rfl
    · obtain ⟨Hpn, Hvn⟩ := Hpv
      have hn0 : n = 0 := by
        obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.1 Hvn
        omega
      subst hn0
      have Hgv : gkvs = [v] := by
        match gkvs, Hlen1, Hvn with
        | [w], _, Hvn => simp at Hvn; subst Hvn; rfl
      subst Hgv
      by_cases hp : p = null
      · ileft
        isplitr
        · ipureintro; exact hp
        unfold claimedBefore
        isplitr
        · ipureintro; simp
        imodintro
        iintro %j %w ⟨%Hj, %Hw⟩
        have hj : j = 0 := by simp at Hj; omega
        subst hj
        simp at Hw; subst Hw
        iexists r
        iframe Hr
        isplitl
        · iunfold revKeyDeleted at Hdel
          icases Hdel with ⟨%sd, %sd', -, #Hsd', %Hd⟩
          unfold revKeyGone
          iexists sd'
          iframe Hsd'
          ipureintro
          intro x hx hxk; exact absurd hxk (Hd.2.2 x hx)
        ipureintro; exact HRr
      · iright
        isplitr
        · ipureintro; exact hp
        iexists v, r
        iframe Hpkv Hr Hdel Htok
        ipureintro; exact ⟨rfl, HRr⟩
  wp_auto
  wp_if_destruct
  · -- no item claimed
    icases Hcase2 with (⟨-, #Hcb2⟩ | ⟨%Hpn, -⟩)
    rotate_left
    · exact absurd rfl Hpn
    wp_if_destruct
    · -- not `More`: the get listed every item; wait for a put from `R`
      have Hsel1 := more_limit1 _ _ false Hl Hc Hmv rfl
      have Hsub : ∀ w ∈ s0, kp <+: w.key → w ∈ gkvs :=
        fun w hw hwk => Hall Hsel1 w ((Hmem w).2 ⟨hw, hwk⟩)
      ihave ⟨%rd, #Hrd, %HRrd, #Hdrained⟩ := drained_intro kp kp R gkvs s0 Hlen1 Hsub $$ [$HRR $Hcb2]
      iunfold getRespRev at HgRev
      icases HgRev with ⟨%hdr, #Hhdr, %Hhdrnn, #HhRev⟩
      wp_auto
      wp_apply wp_slice_literal (l := [evPut])
      isplitr
      · ipureintro; rfl
      iintro %slT ⟨HslT, -⟩
      ipersist HslT
      (try wp_auto)
      wp_apply hWPE client kp kp R _ [evPut] evPut $$ [$Hpkg $Hcc $Hwatch $HslT]
        as %ev %werr Hwr
      · ipureintro
        exact ⟨rfl, List.prefix_refl kp, by omega, by word⟩
      icases Hwr with (⟨%Hwnil, #Hwev⟩ | %Hwne)
      rotate_left
      · obtain ⟨e, rfl⟩ : ∃ e, werr = GoInterface.ok e := by
          cases werr with
          | nil => exact absurd rfl Hwne
          | ok e => exact ⟨e, rfl⟩
        wp_auto
        iapply HΦ
        iframe Hlt
        iright
        ipureintro; exact Hwne
      subst Hwnil
      ihave ⟨%e, %v, %se, #Hev, #Hvkv, #Her, #Hse, %Hp⟩ := waitedEvent_put kp _ R ev $$ Hwev
      obtain ⟨Hvse, Hwfe, Hvk, Hvm, HRe, Hin⟩ := Hp
      obtain ⟨-, -, Hwk⟩ := prefixWatchOp_fields kp R
      obtain ⟨Hwk1, Hwk2⟩ := Hwk Hkp
      rw [Hwk1, Hwk2, inRange_prefix kp e.key Hkp] at Hin
      ihave %Hrevse := etcdState_revs e.rev kp se $$ Hse
      ihave %Hkse := etcdState_keys e.rev kp se $$ Hse
      have Hepos : 0 < sint.Z e.rev := by
        have := Hrevse v Hvse; rw [Hvm] at this; omega
      ihave Hev := eventAt_elim $$ Hev
      icases Hev with ⟨%ekeySl, #HeT, #HeKv, #HeK, #HeKs, #HeM⟩
      wp_auto
      wp_apply wp_bytes_to_string ekeySl e.key DFrac.discard $$ [$HeKs] as -
      (try wp_auto)
      wp_apply hDRK kv kp e.key e.rev rd $$ [$Hlt $Hpkg $Hkv $Hrd] as %ok %derr ⟨Hlt, Hdres⟩
      · (try iframe Hlt)
        ipureintro; exact ⟨Hin, Hepos, by
        have hk := Hkse v Hvse; unfold etcdKeyMax at hk
        rw [Hvk] at hk; word⟩
      icases Hdres with (⟨%Hdnil, %r, #Hr, %Hrr, Hc⟩ | %Hdne)
      rotate_left
      · obtain ⟨Hdne, rfl⟩ := Hdne
        obtain ⟨e', rfl⟩ : ∃ e', derr = GoInterface.ok e' := by
          cases derr with
          | nil => exact absurd rfl Hdne
          | ok e' => exact ⟨e', rfl⟩
        wp_auto
        iapply HΦ
        iframe Hlt
        iright
        ipureintro; exact Hdne
      subst Hdnil
      cases ok
      · -- claimed by another dequeuer: retry
        wp_auto
        rw [method_unfold (t := go.GoType.PointerType Queue.ty) (m := go!"Dequeue")]
        wp_apply IH $$ [$Hlt $Hpkg $Hq $Hlo] as %v' %err' ⟨Hlt, Hres⟩
        · ipureintro; exact Hlo0
        (try wp_auto)
        iapply HΦ
        iframe Hlt
        iexact Hres
      · -- claimed by this call
        simp only [↓reduceIte]
        icases Hc with ⟨#Hdel, Htok⟩
        rw [← Hvk, ← Hvm]
        ihave Hdq := dequeuedAt_intro kp kp v v.modRev r se Hvse (Hvk ▸ Hin) $$ [$Hse $Hdel $Htok]
        ihave %Hmlt := dequeuedAt_modRev_lt kp kp v r $$ Hdq
        rw [Hvm] at Hmlt
        ihave #Hord : queueSelection (GF := GF) kp lo v r $$ []
        · unfold queueSelection
          iexists R, s0
          iframe HRR Hs0
          isplitr
          · ipureintro; omega
          iright
          isplitr
          · ipureintro
            refine ⟨by rw [Hvm]; exact HRe, ?_⟩
            intro a ha hka b hb hkb
            have hax := Hsub a ha hka
            have hbx := Hsub b hb hkb
            match gkvs, Hlen1, hax, hbx with
            | [w], _, ha', hb' =>
              exact (List.mem_singleton.1 ha').trans (List.mem_singleton.1 hb').symm
          imodintro
          iintro %w %Hw
          ihave ⟨%a, #Ha, #Hg, %Hb⟩ := Hdrained $$ %w %Hw
          iexists a
          iframe Ha Hg
          ipureintro; omega
        iunfold kvValAt at Hvkv
        icases Hvkv with ⟨%keySl, %valSl, -, -, -, -, -, #HV, #HVs, -⟩
        wp_auto
        wp_apply wp_bytes_to_string valSl v.value DFrac.discard $$ [$HVs] as -
        (try wp_auto)
        iapply HΦ
        iframe Hlt
        ileft
        isplitr
        · ipureintro; rfl
        iexists v, r
        iframe Hr Hdq Hord
        ipureintro; exact ⟨rfl, by omega⟩
    · -- `More`: retry
      rw [method_unfold (t := go.GoType.PointerType Queue.ty) (m := go!"Dequeue")]
      wp_apply IH $$ [$Hlt $Hpkg $Hq $Hlo] as %v %err ⟨Hlt, Hres⟩
      · (try iframe Hlt)
        ipureintro; exact Hlo0
      (try wp_auto)
      iapply HΦ
      iframe Hlt
      iexact Hres
  · -- the get path: the get's item, claimed by this call
    icases Hcase2 with (⟨%Hpn, -⟩ | ⟨-, %v, %r, %Hgv, #Hpkv, #Hr, #Hdel, Htok, %HRr⟩)
    · exact absurd Hpn Hif
    obtain ⟨Hvsel, Hvmin⟩ := Hfirst v Hgv
    obtain ⟨Hv0, Hvk⟩ := (Hmem v).1 Hvsel
    ihave Hdq := dequeuedAt_intro kp kp v R r s0 Hv0 Hvk $$ [$Hs0 $Hdel $Htok]
    ihave %Hne := dequeuedAt_ne kp kp v R r s0 Hv0 $$ [$Hs0 $Hdq]
    have Hlt : sint.Z R < sint.Z r := by
      have : sint.Z R ≠ sint.Z r := fun h => Hne (by word)
      omega
    ihave #Hord : queueSelection (GF := GF) kp lo v r $$ []
    · unfold queueSelection
      iexists R, s0
      iframe HRR Hs0
      isplitr
      · ipureintro; omega
      ileft
      ipureintro; exact ⟨Hv0, fun w hw hwk => Hvmin w ((Hmem w).2 ⟨hw, hwk⟩)⟩
    iunfold kvValAt at Hpkv
    icases Hpkv with ⟨%keySl, %valSl, -, -, -, -, -, #HV, #HVs, -⟩
    (try wp_auto)
    wp_apply wp_bytes_to_string valSl v.value DFrac.discard $$ [$HVs] as -
    (try wp_auto)
    iapply HΦ
    iframe Hlt
    ileft
    isplitr
    · ipureintro; rfl
    iexists v, r
    iframe Hr Hdq Hord
    ipureintro; exact ⟨rfl, by omega⟩
