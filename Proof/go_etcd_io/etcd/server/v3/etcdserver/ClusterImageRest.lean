/-
**The rest model's membership buckets at a committed log are an image of its members** (crk-noax,
2026-12-05): the proof of `membership.clusterImageOk_restModel.spec`, a trust-boundary axiom until
then (ledger 2026-12-05, coordinator-E #50 7426861090). Lean-first (no Rocq counterpart).

After the bootstrap log, the `members` bucket holds exactly the boot members' records
(`boot_fold`), which are `memBoot`'s (`bootFold_mem`, `memBoot_lookup`); past it, an attribute write
saves the in-memory member it overwrites (every committed entry is above the start's consistent index
`0`, so `v3`), a version request writes `cluster/clusterVersion := semverNorm v` of an accepted `v`
(`clusterVerEntryOk`), and every conf change is refused (`memSync`, `memVoters`: `restEntry_sync`'s
argument). So the bucket stays the image of the in-memory members (`imgInv`), whose strings are valid
UTF-8: the boot members' are plain JSON strings (`ccFold_plain`), the attributes protobuf strings,
which the decoder validates (`attr_utf8`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestPeers
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestPeerCanon
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.clusterImageOk_restModel

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-! ## Valid UTF-8 -/

/-- A plain JSON string (printable ASCII) is valid UTF-8. -/
theorem utf8Valid_of_plain {s : List w8} (h : membership.plainStr s) : utf8Valid s :=
  utf8Valid_of_ascii s fun b hb => by have := (h b hb).2.1; omega

/-- **A committed member-attribute request's strings are valid UTF-8**: protobuf's decoder refuses
a string field that is not (`irrDecodeC_valid`'s `irrStrOk`). -/
theorem attr_utf8 {d : List w8} {rq : apply.IRRModel} {a : apply.MemberAttrModel}
    (h : apply.irrDecode d = some rq) (ha : rq.clusterMemberAttrSet = some a) :
    utf8Valid a.name ∧ ∀ u ∈ a.clientURLs, utf8Valid u := by
  obtain ⟨c, hc, -, rfl⟩ := apply.irrDecode_eq_some h
  have hs := (EtcdPb.irrDecodeC_valid hc).2
  have hm := hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  simp only [apply.irrOfC, Option.map_eq_some_iff] at ha
  obtain ⟨x, hx, rfl⟩ := ha
  have hx' : EtcdPb.clusterMemberAttrSetReqStrOk x := hm x hx
  cases ho : x.memberAttributes with
  | none =>
    simp only [Option.map_none, Option.getD_none]
    exact ⟨rfl, fun u hu => by cases hu⟩
  | some ab =>
    have hv : EtcdPb.attrsStrValid ab := hx' ab ho
    simp only [Option.map_some, Option.getD_some]
    exact ⟨apply.utf8ValidB_of_pbcodec _ hv.1, fun u hu => apply.utf8ValidB_of_pbcodec _ (hv.2 u hu)⟩

/-- A member's strings are plain JSON strings. -/
abbrev memPlain (m : apply.MemberM) : Prop :=
  membership.plainStr m.name ∧ (∀ u ∈ m.peerURLs, membership.plainStr u) ∧
    ∀ u ∈ m.clientURLs, membership.plainStr u

theorem strsOf_plain {v : membership.JVal} {xs : List (List w8)} (h : membership.strsOf v = some xs) :
    ∀ x ∈ xs, membership.plainStr x := by
  unfold membership.strsOf at h
  split at h
  · split at h
    · next hp => cases h; exact hp
    · cases h
  · cases h; intro x hx; cases hx
  · cases h

/-- A decoded member keeps plain strings. -/
theorem ccSet_plain {k : List w8} {v : membership.JVal} {r r' : membership.CcM}
    (h : membership.ccSet k v r = some r') (hr : memPlain r.m) : memPlain r'.m := by
  unfold membership.ccSet at h
  split at h
  · split at h
    · split at h
      · cases h; exact hr
      · cases h
    · cases h
  · split at h
    · obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.1 h
      exact ⟨hr.1, strsOf_plain hx, hr.2.2⟩
    · split at h
      · split at h
        · cases h; exact hr
        · cases h
      · split at h
        · split at h
          · split at h
            · next hs => cases h; exact ⟨hs, hr.2.1, hr.2.2⟩
            · cases h
          · cases h
        · split at h
          · obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.1 h
            exact ⟨hr.1, hr.2.1, strsOf_plain hx⟩
          · split at h
            · split at h
              · cases h; exact hr
              · cases h
            · cases h

theorem ccFold_plain : ∀ (ms : List (List w8 × membership.JVal)) (r r' : membership.CcM),
    membership.ccFold ms r = some r' → memPlain r.m → memPlain r'.m
  | [], r, r', h, hr => by
    simp only [membership.ccFold, Option.some.injEq] at h
    subst h; exact hr
  | (k, v) :: ms, r, r', h, hr => by
    cases hs : membership.ccSet k v r with
    | none => simp [membership.ccFold, hs] at h
    | some r1 =>
      simp only [membership.ccFold, hs, Option.bind_some] at h
      exact ccFold_plain ms r1 r' h (ccSet_plain hs hr)

/-- **A conf change's member, when its context decodes, has valid UTF-8 strings.** -/
theorem ccMemberAt_utf8Ok (cc : ConfChangeM) {id : w64} {prom : Bool}
    (h : membership.ccContextOf cc.context = some (id, prom)) :
    (membership.ccMemberAt cc).utf8Ok := by
  obtain ⟨r, hd, -, -, hm⟩ := membership.ccContextOf_some h
  obtain ⟨-, ms, -, -, hf⟩ := membership.ccDecode_some hd
  have hp := ccFold_plain ms _ r hf (by simp [memPlain, membership.ccZero, membership.plainStr])
  simp only [apply.MemberM.utf8Ok, membership.ccMemberAt, hm]
  exact ⟨utf8Valid_of_plain hp.1, fun u hu => utf8Valid_of_plain (hp.2.1 u hu),
    fun u hu => utf8Valid_of_plain (hp.2.2 u hu)⟩

theorem ccMemberAt_utf8 (cc : ConfChangeM) {id : w64} {prom : Bool}
    (h : membership.ccContextOf cc.context = some (id, prom)) :
    utf8Valid (membership.ccMemberAt cc).name ∧
      ∀ u ∈ (membership.ccMemberAt cc).clientURLs, utf8Valid u := by
  have hv := ccMemberAt_utf8Ok cc h
  exact ⟨hv.1, hv.2.2⟩

/-! ## The boot members -/

/-- **A boot member is a boot entry's change's member.** -/
theorem memBoot_lookup_some (boot : List EntryM) (id : w64) (mm : apply.MemberM)
    (h : (memBoot boot).lookup id = some mm) :
    ∃ e ∈ boot, ∃ cc, ccDecodeV1 e.Data' = some cc ∧ mm = membership.ccMemberAt cc := by
  unfold memBoot at h
  suffices H : ∀ (l : List EntryM) (acc : GMap w64 apply.MemberM),
      (∀ mm, acc.lookup id = some mm →
        ∃ e ∈ boot, ∃ cc, ccDecodeV1 e.Data' = some cc ∧ mm = membership.ccMemberAt cc) →
      (∀ e ∈ l, e ∈ boot) →
      ∀ mm, (l.foldl (fun mem e => match ccDecodeV1 e.Data' with
        | some cc => mem.insert cc.nodeId (membership.ccMemberAt cc)
        | none => mem) acc).lookup id = some mm →
        ∃ e ∈ boot, ∃ cc, ccDecodeV1 e.Data' = some cc ∧ mm = membership.ccMemberAt cc from
    H boot ∅ (fun mm h => by simp at h) (fun _ h => h) mm h
  intro l
  induction l with
  | nil => intro acc hacc _ mm h; exact hacc mm h
  | cons e l ih =>
    intro acc hacc hl mm h
    rw [List.foldl_cons] at h
    refine ih _ ?_ (fun e' he' => hl e' (List.mem_cons_of_mem _ he')) mm h
    intro mm' h'
    split at h'
    · next cc hd =>
      simp only [GMap.lookup_insert_eq_iff] at h'
      split at h'
      · cases h'; exact ⟨e, hl e List.mem_cons_self, cc, hd, rfl⟩
      · exact hacc mm' h'
    · exact hacc mm' h'

/-- A conf entry leaves the `cluster` bucket. -/
theorem restEntry_conf_cluster (c0 : w64) (e : EntryModel) (r : apply.RestM) (ht : e.typ ≠ W32 0) :
    (restEntry c0 e r).bk.lookup go!"cluster" = r.bk.lookup go!"cluster" := by
  unfold restEntry
  rw [if_neg ht]
  cases ccDecodeV1 e.data with
  | none => rfl
  | some cc =>
    simp only
    unfold ccRest
    split
    · split
      · exact putIn_other _ _ _ _ _ (by decide)
      · split
        · rw [putIn_other _ _ _ _ _ (by decide), delIn_other _ _ _ _ (by decide)]
        · rfl
    · rfl

/-- A put's own bucket. -/
theorem putIn_lookup_self (r : apply.RestM) (n k v : GoString) :
    ((r.putIn n k v).bk.lookup n).getD ∅ = ((r.bk.lookup n).getD ∅).insert k v := by
  simp [apply.RestM.putIn, GMap.lookup_insert]

/-! ## The invariant -/

/-- **The membership buckets are an image of the in-memory members** (the `members` bucket's
records exactly the members' encodings under their ids, their names and client URLs valid UTF-8; the
`cluster` bucket's version an accepted one's normal form, no downgrade record). -/
def imgInv (r : apply.RestM) : Prop :=
  (∀ k v, (memBktOf r.bk).lookup k = some v ↔
    ∃ id mm, r.mem.lookup id = some mm ∧ k = apply.memberKey id ∧ v = apply.memberEnc mm) ∧
  (∀ id mm, r.mem.lookup id = some mm → utf8Valid mm.name ∧ ∀ u ∈ mm.clientURLs, utf8Valid u) ∧
  (∀ s, ((r.bk.lookup go!"cluster").getD ∅).lookup apply.clusterVersionKey = some s →
    ∃ v, s = apply.semverNorm v ∧ apply.semverValid v ∧ apply.semverAtMostServer v) ∧
  ((r.bk.lookup go!"cluster").getD ∅).lookup apply.clusterDowngradeKey = none

/-- An alarm request's step keeps the image (#89 a1): it writes only the alarm bucket. -/
theorem imgInv_restAlarmOf (rq : apply.IRRModel) (v3 : Bool) (r : apply.RestM) (h : imgInv r) :
    imgInv (apply.restAlarmOf rq v3 r) := by
  have hm := apply.restAlarmOf_mem rq v3 r
  have h1 := apply.restAlarmOf_lookup_ne rq v3 r go!"members" (by decide)
  have h2 := apply.restAlarmOf_lookup_ne rq v3 r go!"cluster" (by decide)
  unfold imgInv memBktOf at h ⊢
  rw [hm, h1, h2]; exact h

/-- **A committed entry past the boot keeps the image.** -/
theorem imgInv_step (ps : List w64) {cov : List w64} (e : EntryModel) (r : apply.RestM)
    (hs : memSync ps r) (hvot : memVoters ps cov r)
    (hcc : e.typ ≠ W32 0 → ∀ cc, ccDecodeV1 e.data = some cc → ccApplyOk (GMap.listToSet ps) cc)
    (hver : clusterVerEntryOk e) (hidx : 0 < uint.Z e.index) (hI : imgInv r) :
    imgInv (restEntry (W64 0) e r) := by
  have hv3 : decide (uint.Z (W64 0) < uint.Z e.index) = true := by
    simp only [decide_eq_true_eq]; word
  by_cases ht : e.typ = W32 0
  · by_cases hd : e.data = []
    · rw [restEntry_nodata _ _ _ ht hd]; exact hI
    · cases hq : apply.irrDecode e.data with
      | none => unfold restEntry; rw [if_pos ht, if_neg hd, hq]; exact hI
      | some rq =>
        rw [restEntry_normal _ _ rq _ ht hd hq, hv3]
        unfold apply.restAfter
        cases hver' : rq.clusterVersionSet with
        | some ver =>
          have hok := (hver ht hd rq hq).1 ver hver'
          show imgInv (r.putIn go!"cluster" apply.clusterVersionKey (apply.semverNorm ver))
          obtain ⟨h1, h2, h3, h4⟩ := hI
          refine ⟨fun k v => ?_, h2, fun s hs' => ?_, ?_⟩
          · rw [memBktOf_putIn_other _ _ _ _ (by decide)]; exact h1 k v
          · rw [putIn_lookup_self, GMap.lookup_insert_eq_iff] at hs'
            split at hs'
            · cases hs'; exact ⟨ver, rfl, hok⟩
            · next hne => exact absurd rfl hne
          · rw [putIn_lookup_self, GMap.lookup_insert_ne _ _
              (by unfold apply.clusterVersionKey apply.clusterDowngradeKey; decide)]
            exact h4
        | none =>
          cases ha : rq.clusterMemberAttrSet with
          | none => exact imgInv_restAlarmOf rq _ r hI
          | some a =>
            have hu := attr_utf8 hq ha
            dsimp only
            unfold apply.restUpdateAttrs
            cases hl : r.mem.lookup a.memberID with
            | none => exact hI
            | some mm =>
              show imgInv ((({ r with mem := r.mem.insert a.memberID (mm.withAttrs a) } :
                apply.RestM)).putIn go!"members" (apply.memberKey a.memberID)
                (apply.memberEnc (mm.withAttrs a)))
              obtain ⟨h1, h2, h3, h4⟩ := hI
              refine ⟨fun k v => ?_, fun id mm' hl' => ?_, fun s hs' => ?_, ?_⟩
              · rw [memBktOf_putIn_members, GMap.lookup_insert_eq_iff, apply.RestM.putIn_mem]
                dsimp only
                split
                · next hk =>
                  constructor
                  · intro hv; cases hv
                    exact ⟨a.memberID, mm.withAttrs a, GMap.lookup_insert _ _ _, hk.symm, rfl⟩
                  · rintro ⟨id, mm', hl', rfl, rfl⟩
                    have he := apply.memberKey_inj _ _ hk
                    subst he
                    rw [GMap.lookup_insert] at hl'
                    cases hl'; rfl
                · next hk =>
                  change (memBktOf r.bk).lookup k = some v ↔ _
                  rw [h1]
                  constructor
                  · rintro ⟨id, mm', hl', rfl, rfl⟩
                    refine ⟨id, mm', ?_, rfl, rfl⟩
                    rw [GMap.lookup_insert_ne _ _ (fun he => hk (by rw [he]))]; exact hl'
                  · rintro ⟨id, mm', hl', rfl, rfl⟩
                    have hne : a.memberID ≠ id := fun he => hk (by rw [he])
                    rw [GMap.lookup_insert_ne _ _ hne] at hl'
                    exact ⟨id, mm', hl', rfl, rfl⟩
              · rw [apply.RestM.putIn_mem] at hl'
                dsimp only at hl'
                simp only [GMap.lookup_insert_eq_iff] at hl'
                split at hl'
                · cases hl'; exact hu
                · exact h2 id mm' hl'
              · rw [putIn_other _ _ _ _ _ (by decide)] at hs'
                exact h3 s hs'
              · rw [putIn_other _ _ _ _ _ (by decide)]
                exact h4
  · unfold restEntry
    rw [if_neg ht]
    cases hc : ccDecodeV1 e.data with
    | none => exact hI
    | some cc =>
      obtain ⟨hty, hin, hctx⟩ := hcc ht cc hc
      have hin' : cc.nodeId ∈ ps := (GMap.elem_of_list_to_set _ _).1 hin
      have hf : membership.ccValidOn r.bk cc = false := by
        rcases hctx with ⟨hctx, -⟩ | hctx
        · exact ccValidOn_false ps r cc hs hty hin' (membership.ccIsPromote_of _ _ _ hctx)
        · exact ccValidOn_promote_false ps r cc hvot hty (membership.ccIsPromote_of _ _ _ hctx)
      show imgInv (ccRest _ cc r)
      unfold ccRest
      rw [if_neg (by rintro ⟨-, h⟩; rw [hf] at h; cases h)]
      exact hI

/-- **The log past the boot keeps the image** (and the sync). -/
theorem imgInv_fold (ps : List w64) {cov : List w64} (R : List EntryModel) (r : apply.RestM)
    (hs : memSync ps r) (hv : memVoters ps cov r)
    (hcc : ∀ e ∈ R, e.typ ≠ W32 0 → ∀ cc, ccDecodeV1 e.data = some cc →
      ccApplyOk (GMap.listToSet ps) cc)
    (hver : ∀ e ∈ R, clusterVerEntryOk e) (hidx : ∀ e ∈ R, 0 < uint.Z e.index) (hI : imgInv r) :
    imgInv (R.foldl (fun r m => restEntry (W64 0) m r) r) ∧
      memSync ps (R.foldl (fun r m => restEntry (W64 0) m r) r) := by
  induction R generalizing r with
  | nil => exact ⟨hI, hs⟩
  | cons e R ih =>
    rw [List.foldl_cons]
    have hce := hcc e List.mem_cons_self
    exact ih _ (restEntry_sync ps (W64 0) e r hs hv hce).2 (restEntry_memVoters ps (W64 0) e r hv hce)
      (fun e' he' => hcc e' (List.mem_cons_of_mem _ he'))
      (fun e' he' => hver e' (List.mem_cons_of_mem _ he'))
      (fun e' he' => hidx e' (List.mem_cons_of_mem _ he'))
      (imgInv_step ps e r hs hv hce (hver e List.mem_cons_self) (hidx e List.mem_cons_self) hI)

/-- **The rest model after the bootstrap log is an image of the boot members.** -/
theorem imgInv_boot (ps : List w64) (boot : List EntryM)
    (hps : srvBootLogOk ps boot) (hnd : ps.Nodup) (hurl : bootURLsOk boot)
    (hbcc : ∀ e ∈ boot, ∀ cc, ccDecodeV1 e.Data' = some cc → ccAddOk (GMap.listToSet ps) cc) :
    imgInv (boot.foldl (fun r e => restEntry (W64 0) (EntryModel.ofM e) r) (restBoot boot)) := by
  have hids := bootSaved_ids ps boot hps
  have hndS : ((bootSaved boot).map (·.id)).Nodup := by rw [hids]; exact hnd
  have h0 : bootInv ps [] (restBoot boot) := by
    refine ⟨memOk_memBoot ps boot hbcc, fun k v => ?_, ?_⟩
    · simp [memBktOf, restBoot, restBootBk, GMap.lookup_insert_eq_iff, bootSaved]
    · simp [restBoot, restBootBk, GMap.lookup_insert_eq_iff]
  have hall : ∀ e ∈ boot, e.Type' = W32 1 ∧ 0 < uint.Z e.Index' ∧
      ∃ cc, ccDecodeV1 e.Data' = some cc ∧ ccAddOk (GMap.listToSet ps) cc := by
    intro e he
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
    obtain ⟨-, -, hkk⟩ := hps
    obtain ⟨-, hix, hty, cc, hd, -, -⟩ := hkk k _ (List.getElem?_eq_getElem hk)
    exact ⟨hty, by rw [hix]; omega, cc, hd, hbcc _ he cc hd⟩
  have h1 := boot_fold ps [] boot _ h0 hall (by simpa [hids] using hnd) (by simpa using hurl)
  simp only [List.nil_append] at h1
  obtain ⟨-, hb, -⟩ := h1
  have hbt : ∀ e ∈ boot, e ∈ boot ∧ e.Type' = W32 1 ∧
      ∀ cc, ccDecodeV1 e.Data' = some cc → cc.type = W32 0 ∧ membership.ccIsPromote cc.context = false := by
    intro e he
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
    obtain ⟨-, -, hkk⟩ := hps
    obtain ⟨-, -, hty, m, hd, hmt, -⟩ := hkk k _ (List.getElem?_eq_getElem hk)
    exact ⟨he, hty, fun cc hd' => ⟨(hbcc _ he cc hd').1,
      membership.ccIsPromote_of _ _ _ (hbcc _ he cc hd').2.2.1⟩⟩
  have hmem := bootFold_mem boot hndS boot hbt (restBoot boot) (fun _ => rfl)
  have hval := memValid_memBoot boot hurl
  have hcl : ∀ (Q : List EntryM), (∀ e ∈ Q, e.Type' = W32 1) → ∀ r : apply.RestM,
      (Q.foldl (fun r e => restEntry (W64 0) (EntryModel.ofM e) r) r).bk.lookup go!"cluster" =
        r.bk.lookup go!"cluster" := by
    intro Q
    induction Q with
    | nil => intro _ r; rfl
    | cons e Q ih =>
      intro hQ r
      have hte : (EntryModel.ofM e).typ ≠ W32 0 := by
        simp only [EntryModel.ofM, hQ e List.mem_cons_self]; decide
      rw [List.foldl_cons, ih (fun e' he' => hQ e' (List.mem_cons_of_mem _ he')),
        restEntry_conf_cluster _ _ _ hte]
  have hcl0 := hcl boot (fun e he => (hall e he).1) (restBoot boot)
  have hrb : (restBoot boot).bk.lookup go!"cluster" = some ∅ := by
    simp [restBoot, restBootBk, GMap.lookup_insert_eq_iff]
  refine ⟨fun k v => ?_, fun id mm hl => ?_, fun s hs => ?_, ?_⟩
  · rw [hb]
    constructor
    · rintro ⟨mm, hmm, rfl, rfl⟩
      obtain ⟨e, he, hmm'⟩ := List.mem_filterMap.1 hmm
      obtain ⟨cc, hd, rfl⟩ := Option.map_eq_some_iff.1 hmm'
      refine ⟨cc.nodeId, membership.ccMemberAt cc, ?_, rfl, rfl⟩
      rw [hmem]; exact memBoot_lookup boot hndS e he cc hd
    · rintro ⟨id, mm, hl, rfl, rfl⟩
      rw [hmem] at hl
      have hid := (hval id _ hl).1
      obtain ⟨e, he, cc, hd, rfl⟩ := memBoot_lookup_some boot id _ hl
      exact ⟨membership.ccMemberAt cc, List.mem_filterMap.2 ⟨e, he, by simp [hd]⟩,
        by rw [hid], rfl⟩
  · rw [hmem] at hl
    obtain ⟨e, he, cc, hd, rfl⟩ := memBoot_lookup_some boot id _ hl
    exact ccMemberAt_utf8 cc (hbcc e he cc hd).2.2.1
  · rw [hcl0, hrb] at hs; simp at hs
  · rw [hcl0, hrb]; simp

/-- **The rest model's buckets at a committed log past the boot are an image of its members**: a
log `boot ++ R` of the voters `ps`' bootstrap log (`srvBootLogOk`, distinct, `bootURLsOk`, the boot
policy's) and committed entries above the start's consistent index `0`, of the server's policy, whose
cluster requests `Recover` accepts. -/
theorem restModel_clusterImageOk (ps : List w64) (boot : List EntryM) (R : List EntryModel)
    (hps : srvBootLogOk ps boot) (hnd : ps.Nodup) (hurl : bootURLsOk boot)
    (hbcc : ∀ e ∈ boot, ∀ cc, ccDecodeV1 e.Data' = some cc → ccAddOk (GMap.listToSet ps) cc)
    (hcc : ∀ e ∈ R, e.typ ≠ W32 0 → ∀ cc, ccDecodeV1 e.data = some cc →
      ccApplyOk (GMap.listToSet ps) cc)
    (hver : ∀ e ∈ R, clusterVerEntryOk e) (hidx : ∀ e ∈ R, 0 < uint.Z e.index) :
    membership.clusterImageOk (restModel (W64 0) boot (boot.map EntryModel.ofM ++ R)).bk
      (restModel (W64 0) boot (boot.map EntryModel.ofM ++ R)).mem := by
  have hcanon := restModel_peerCanon (W64 0) boot (boot.map EntryModel.ofM ++ R)
  have hfold : restModel (W64 0) boot (boot.map EntryModel.ofM ++ R) =
      R.foldl (fun r m => restEntry (W64 0) m r)
        (boot.foldl (fun r e => restEntry (W64 0) (EntryModel.ofM e) r) (restBoot boot)) := by
    simp [restModel, List.foldl_append, List.foldl_map]
  rw [hfold] at hcanon ⊢
  obtain ⟨⟨h1, h2, h3, h4⟩, ⟨-, hrm, hm⟩⟩ := imgInv_fold ps R _ (memSync_boot ps boot hps hnd hurl hbcc)
    (memVoters_boot ps boot hps hnd hurl hbcc) hcc hver hidx (imgInv_boot ps boot hps hnd hurl hbcc)
  unfold membership.clusterImageOk membership.memBucketsOk
  refine ⟨fun id mm hl => ?_, fun k v hk => ?_, fun k => ?_, h3, h4⟩
  · have hl' := hl
    change GMap.lookup _ id = some mm at hl'
    refine ⟨(hm id mm hl').1, (h1 _ _).2 ⟨id, mm, hl', rfl, rfl⟩, ?_, hcanon id mm hl⟩
    unfold apply.MemberM.utf8Ok
    exact ⟨(h2 id mm hl').1, (hm id mm hl').2, (h2 id mm hl').2⟩
  · obtain ⟨id, mm, hl, rfl, -⟩ := (h1 k v).1 hk
    refine ⟨id, rfl, ?_⟩
    change (GMap.lookup _ id).isSome = true
    rw [hl]; rfl
  · rw [hrm]; simp

/-! ## A restart inside the bootstrap batch (F12 (A2), 2026-12-10, coordinator-E #84 7579347796)

`restModelAt c0 b k L` starts from the first `k` boot members (`restBootAt`). The boot entries in `L` validate in turn
(`boot_valid`, on a shadow state with `boot_step`'s invariant and the same buckets: the buckets of a conf entry are a
function of the buckets) and put back the boot member at their node, so after the first `n` boot entries the members
are the first `max k n` boot members' (`restModelAt_window`), and once `L` holds the boot log `restModelAt` is
`restModel` (`restModelAt_catch`). -/

/-- The boot facts of a prefix of the boot log. -/
theorem srvBootLogOk_take (ps : List w64) (b : List EntryM) (n : Nat) (h : srvBootLogOk ps b) :
    srvBootLogOk (ps.take n) (b.take n) := by
  obtain ⟨hlen, hlt, hk⟩ := h
  unfold srvBootLogOk
  refine ⟨by simp [List.length_take, hlen], ?_, fun k e he => ?_⟩
  · have := Nat.min_le_right n b.length
    rw [List.length_take]; omega
  · rw [List.getElem?_take] at he
    split at he
    · next hkn =>
      obtain ⟨h1, h2, h3, m, hd, hm, hp⟩ := hk k e he
      refine ⟨h1, h2, h3, m, hd, hm, ?_⟩
      rw [List.getElem?_take, if_pos hkn]; exact hp
    · cases he

/-- The boot members' URL facts of a prefix of the boot log. -/
theorem bootURLsOk_take (b : List EntryM) (n : Nat) (h : bootURLsOk b) : bootURLsOk (b.take n) := by
  have hs : List.Sublist (bootMembers (b.take n)) (bootMembers b) := by
    unfold bootMembers; exact (List.take_sublist n b).filterMap _
  unfold bootURLsOk at h ⊢
  exact ⟨fun mm hmm => h.1 mm (hs.subset hmm), h.2.sublist hs⟩

/-- A boot member is a boot entry's change's member, under its node. -/
theorem memBoot_some_saved (ps : List w64) (T : List EntryM)
    (hbcc : ∀ e ∈ T, ∀ cc, ccDecodeV1 e.Data' = some cc → ccAddOk (GMap.listToSet ps) cc)
    (f : w64) (mm : apply.MemberM) (hl : (memBoot T).lookup f = some mm) :
    ∃ e ∈ T, ∃ cc, ccDecodeV1 e.Data' = some cc ∧ cc.nodeId = f ∧ mm = membership.ccMemberAt cc := by
  obtain ⟨e, he, cc, hd, rfl⟩ := memBoot_lookup_some T f mm hl
  exact ⟨e, he, cc, hd, (memOk_memBoot ps T hbcc f _ hl).1, rfl⟩

/-- The boot members of a sub-list are the list's, its saved ids distinct. -/
theorem memBoot_mono (ps : List w64) (T T' : List EntryM) (hsub : ∀ e ∈ T', e ∈ T)
    (hndT : ((bootSaved T).map (·.id)).Nodup)
    (hbcc : ∀ e ∈ T', ∀ cc, ccDecodeV1 e.Data' = some cc → ccAddOk (GMap.listToSet ps) cc)
    (f : w64) (mm : apply.MemberM) (hl : (memBoot T').lookup f = some mm) :
    (memBoot T).lookup f = some mm := by
  obtain ⟨e, he, cc, hd, rfl, rfl⟩ := memBoot_some_saved ps T' hbcc f mm hl
  exact memBoot_lookup T hndT e (hsub e he) cc hd

/-- A boot member's id is a saved one. -/
theorem memBoot_some_mem (ps : List w64) (T : List EntryM)
    (hbcc : ∀ e ∈ T, ∀ cc, ccDecodeV1 e.Data' = some cc → ccAddOk (GMap.listToSet ps) cc)
    (f : w64) (mm : apply.MemberM) (hl : (memBoot T).lookup f = some mm) :
    f ∈ (bootSaved T).map (·.id) := by
  obtain ⟨e, he, cc, hd, rfl, -⟩ := memBoot_some_saved ps T hbcc f mm hl
  exact List.mem_map.2 ⟨membership.ccMemberAt cc, List.mem_filterMap.2 ⟨e, he, by simp [hd]⟩, rfl⟩

/-- The first start's buckets, with no member: `bootInv` before any boot entry. -/
theorem bootInv_start (ps : List w64) : bootInv ps [] (⟨restBootBk, ∅⟩ : apply.RestM) := by
  refine ⟨fun id mm h => by simp at h, fun k v => ?_, ?_⟩
  · simp [memBktOf, restBootBk, GMap.lookup_insert_eq_iff, bootSaved]
  · simp [restBootBk, GMap.lookup_insert_eq_iff]

/-- **The boot entries `Q` after `P` bring a restart's members to the boot members of `T`**: from members that are
`T`'s except at nodes `Q` adds (absent there), each boot `AddNode` validates (`boot_valid` on the shadow `r1`, which has
`boot_step`'s invariant and the same buckets) and puts back `T`'s member at its node. -/
theorem bootFold_at (ps : List w64) (T : List EntryM) (hndT : ((bootSaved T).map (·.id)).Nodup)
    (P Q : List EntryM) (hQT : ∀ e ∈ Q, e ∈ T)
    (hall : ∀ e ∈ Q, e.Type' = W32 1 ∧ 0 < uint.Z e.Index' ∧
      ∃ cc, ccDecodeV1 e.Data' = some cc ∧ ccAddOk (GMap.listToSet ps) cc)
    (hnd : ((bootSaved (P ++ Q)).map (·.id)).Nodup) (hurl : bootURLsOk (P ++ Q))
    (r1 r2 : apply.RestM) (h1 : bootInv ps P r1) (hbk : r2.bk = r1.bk)
    (hm : ∀ f, r2.mem.lookup f = (memBoot T).lookup f ∨
      (r2.mem.lookup f = none ∧ f ∈ (bootSaved Q).map (·.id))) :
    (Q.foldl (fun r e => restEntry (W64 0) (EntryModel.ofM e) r) r2).bk =
        (Q.foldl (fun r e => restEntry (W64 0) (EntryModel.ofM e) r) r1).bk ∧
      ∀ f, (Q.foldl (fun r e => restEntry (W64 0) (EntryModel.ofM e) r) r2).mem.lookup f =
        (memBoot T).lookup f := by
  induction Q generalizing P r1 r2 with
  | nil =>
    refine ⟨hbk, fun f => ?_⟩
    rcases hm f with h | ⟨-, h⟩
    · exact h
    · simp [bootSaved] at h
  | cons e Q ih =>
    simp only [List.foldl_cons]
    obtain ⟨hty, hidx, cc, hd, hok⟩ := hall e List.mem_cons_self
    -- `boot_fold`'s facts about what is saved before `e`
    have hPe : P ++ e :: Q = (P ++ [e]) ++ Q := by simp
    have hsv : bootSaved (P ++ e :: Q) = bootSaved P ++ membership.ccMemberAt cc :: bootSaved Q := by
      rw [hPe, bootSaved_append, bootSaved_append, bootSaved_single e cc hd]; simp
    have hnd0 := hnd
    have hurl0 := hurl
    rw [hsv, List.map_append, List.map_cons] at hnd
    have hndP : ((bootSaved P).map (·.id)).Nodup := (List.nodup_append.1 hnd).1
    have hnew : cc.nodeId ∉ (bootSaved P).map (·.id) := by
      intro hm'
      exact (List.nodup_append.1 hnd).2.2 _ hm' _ List.mem_cons_self rfl
    obtain ⟨hu, hpw⟩ := hurl
    have hpw' : ((bootSaved (P ++ e :: Q)).map (·.peerURLs)).Pairwise
        (fun a b => ∀ u ∈ a, u ∉ b) := by
      rw [bootSaved_peerURLs, List.pairwise_map]; exact hpw
    have huS : ∀ mm ∈ bootSaved (P ++ e :: Q), ∀ u ∈ mm.peerURLs, utf8Valid u := by
      intro mm hmm u hu'
      have : mm.peerURLs ∈ (bootMembers (P ++ e :: Q)).map (·.peerURLs) := by
        rw [← bootSaved_peerURLs]; exact List.mem_map.2 ⟨mm, hmm, rfl⟩
      obtain ⟨mm', hmm', he⟩ := List.mem_map.1 this
      exact hu mm' hmm' u (he ▸ hu')
    rw [hsv, List.map_append, List.map_cons, List.pairwise_append] at hpw'
    have hu0 : ∀ mm ∈ bootSaved P, ∀ u ∈ mm.peerURLs, utf8Valid u :=
      fun mm hmm => huS mm (by rw [hsv]; exact List.mem_append_left _ hmm)
    have hdisj : ∀ mm ∈ bootSaved P, ∀ u ∈ mm.peerURLs,
        u ∉ (membership.ccMemberOf cc.context).peerURLs :=
      fun mm hmm u hu' => hpw'.2.2 _ (List.mem_map.2 ⟨mm, hmm, rfl⟩) _ List.mem_cons_self u hu'
    have hv : membership.ccValidOn r1.bk cc = true := boot_valid ps P r1 h1 cc hok hnew hndP hu0 hdisj
    have hv2 : membership.ccValidOn r2.bk cc = true := by rw [hbk]; exact hv
    -- `e`'s step on a state whose buckets it validates on: its member put in
    have hstep : ∀ r : apply.RestM, membership.ccValidOn r.bk cc = true →
        restEntry (W64 0) (EntryModel.ofM e) r =
          ({ r with mem := r.mem.insert cc.nodeId (membership.ccMemberAt cc) } : apply.RestM).putIn
            go!"members" (apply.memberKey cc.nodeId) (apply.memberEnc (membership.ccMemberAt cc)) := by
      intro r hvr
      have htyne : (EntryModel.ofM e).typ ≠ W32 0 := by
        simp only [EntryModel.ofM, hty]; decide
      have hv3 : decide (uint.Z (W64 0) < uint.Z (EntryModel.ofM e).index) = true := by
        simp only [EntryModel.ofM]; simpa using hidx
      unfold restEntry
      rw [if_neg htyne]
      simp only [EntryModel.ofM, hd]
      erw [hv3]
      rw [ccRest_add cc r (Or.inl hok.1) (membership.ccIsPromote_of _ _ _ hok.2.2.1) hvr]
    refine ih (P ++ [e]) (fun e' he' => hQT e' (List.mem_cons_of_mem _ he'))
      (fun e' he' => hall e' (List.mem_cons_of_mem _ he')) (hPe ▸ hnd0) (hPe ▸ hurl0) _ _
      (boot_step ps P e r1 h1 hty hidx cc hd hok hnew hndP hu0 hdisj) ?_ ?_
    · rw [hstep r1 hv, hstep r2 hv2]
      simp only [apply.RestM.putIn_bk, hbk]
    · intro f
      rw [hstep r2 hv2, apply.RestM.putIn_mem]
      simp only [GMap.lookup_insert_eq_iff]
      split
      · next hf =>
        left; rw [← hf, memBoot_lookup T hndT e (hQT e List.mem_cons_self) cc hd]
      · next hf =>
        rcases hm f with h | ⟨hn, hin⟩
        · exact Or.inl h
        · refine Or.inr ⟨hn, ?_⟩
          have hsvc : bootSaved (e :: Q) = membership.ccMemberAt cc :: bootSaved Q := by
            simp [bootSaved, hd]
          rw [hsvc, List.map_cons] at hin
          rcases List.mem_cons.1 hin with h | h
          · exact absurd h.symm hf
          · exact h

/-- The boot log's entries, from `srvBootLogOk` and the boot policy. -/
theorem srvBootLog_all (ps : List w64) (b : List EntryM) (hps : srvBootLogOk ps b)
    (hbcc : ∀ e ∈ b, ∀ cc, ccDecodeV1 e.Data' = some cc → ccAddOk (GMap.listToSet ps) cc) :
    ∀ e ∈ b, e.Type' = W32 1 ∧ 0 < uint.Z e.Index' ∧
      ∃ cc, ccDecodeV1 e.Data' = some cc ∧ ccAddOk (GMap.listToSet ps) cc := by
  intro e he
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
  obtain ⟨-, -, hkk⟩ := hps
  obtain ⟨-, hix, hty, cc, hd, -, -⟩ := hkk k _ (List.getElem?_eq_getElem hk)
  exact ⟨hty, by rw [hix]; omega, cc, hd, hbcc _ he cc hd⟩

/-- The shared bootstrap policy supplies the exact entry shape used for
    bucket agreement, including the exclusion of promotion. -/
theorem srvBootLog_restAdd {ps : List w64} {b : List EntryM} (hps : srvBootLogOk ps b)
    (hbcc : ∀ e ∈ b, ∀ cc, ccDecodeV1 e.Data' = some cc → ccAddOk (GMap.listToSet ps) cc)
    (m : EntryModel) (hm : m ∈ b.map EntryModel.ofM) : restBootAdd m := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
  obtain ⟨ht, _, cc, hd, h⟩ := srvBootLog_all ps b hps hbcc e he
  exact ⟨ht, cc, hd, h.1, membership.ccIsPromote_of _ _ _ h.2.2.1⟩

/-- The saved ids of a prefix of the boot log are distinct. -/
theorem bootSaved_take_nodup (b : List EntryM) (j : Nat) (h : ((bootSaved b).map (·.id)).Nodup) :
    ((bootSaved (b.take j)).map (·.id)).Nodup := by
  have hs : List.Sublist (bootSaved (b.take j)) (bootSaved b) := by
    unfold bootSaved; exact (List.take_sublist j b).filterMap _
  exact h.sublist (hs.map _)

/-- (F12 (A2)) **The members inside the bootstrap batch**: after the first `n` boot entries, from the first `k` boot
members, the in-memory members are the first `max k n` boot members'. -/
theorem restModelAt_window (ps : List w64) (b : List EntryM) (k n : Nat)
    (hps : srvBootLogOk ps b) (hnd : ps.Nodup) (hurl : bootURLsOk b)
    (hbcc : ∀ e ∈ b, ∀ cc, ccDecodeV1 e.Data' = some cc → ccAddOk (GMap.listToSet ps) cc) :
    (restModelAt (W64 0) b k ((b.take n).map EntryModel.ofM)).mem = memBoot (b.take (max k n)) := by
  have hndS : ((bootSaved b).map (·.id)).Nodup := by rw [bootSaved_ids ps b hps]; exact hnd
  have hall := srvBootLog_all ps b hps hbcc
  have hbt : ∀ j, ∀ e ∈ b.take j, ∀ cc, ccDecodeV1 e.Data' = some cc → ccAddOk (GMap.listToSet ps) cc :=
    fun j e he => hbcc e (List.mem_of_mem_take he)
  have hm : ∀ f, (restBootAt b k).mem.lookup f = (memBoot (b.take (max k n))).lookup f ∨
      ((restBootAt b k).mem.lookup f = none ∧ f ∈ (bootSaved (b.take n)).map (·.id)) := by
    intro f
    rw [show (restBootAt b k).mem = memBoot (b.take k) from rfl]
    cases hl : (memBoot (b.take k)).lookup f with
    | some mm =>
      exact Or.inl (memBoot_mono ps _ _
        (fun e he => (List.take_sublist_take_left (Nat.le_max_left k n)).subset he)
        (bootSaved_take_nodup b _ hndS) (hbt k) f mm hl).symm
    | none =>
      cases hl' : (memBoot (b.take (max k n))).lookup f with
      | none => exact Or.inl rfl
      | some mm =>
        refine Or.inr ⟨rfl, ?_⟩
        have hin := memBoot_some_mem ps _ (hbt _) f mm hl'
        by_cases hkn : k ≤ n
        · rwa [Nat.max_eq_right hkn] at hin
        · rw [Nat.max_eq_left (by omega : n ≤ k), hl] at hl'
          cases hl'
  obtain ⟨-, hmem⟩ := bootFold_at ps (b.take (max k n)) (bootSaved_take_nodup b _ hndS) [] (b.take n)
    (fun e he => (List.take_sublist_take_left (Nat.le_max_right k n)).subset he)
    (fun e he => hall e (List.mem_of_mem_take he))
    (by rw [List.nil_append]; exact bootSaved_take_nodup b n hndS)
    (by rw [List.nil_append]; exact bootURLsOk_take b n hurl)
    ⟨restBootBk, ∅⟩ (restBootAt b k) (bootInv_start ps) rfl hm
  apply GMap.ext
  intro f
  unfold restModelAt
  rw [List.foldl_map]
  exact hmem f

/-- (F12 (A2)) **Once the log holds the boot log, `restModelAt` is `restModel`** (whatever `k`), under the boot log's
facts (each boot entry validates in turn and puts back its boot member). -/
theorem restModelAt_catch (ps : List w64) (b : List EntryM) (k : Nat) (R : List EntryModel)
    (hps : srvBootLogOk ps b) (hnd : ps.Nodup) (hurl : bootURLsOk b)
    (hbcc : ∀ e ∈ b, ∀ cc, ccDecodeV1 e.Data' = some cc → ccAddOk (GMap.listToSet ps) cc) :
    restModelAt (W64 0) b k (b.map EntryModel.ofM ++ R) = restModel (W64 0) b (b.map EntryModel.ofM ++ R) := by
  have hndS : ((bootSaved b).map (·.id)).Nodup := by rw [bootSaved_ids ps b hps]; exact hnd
  have hall := srvBootLog_all ps b hps hbcc
  have hext : ∀ x y : apply.RestM, x.bk = y.bk → x.mem = y.mem → x = y := by
    intro x y h1 h2
    obtain ⟨a, m1⟩ := x
    obtain ⟨c, m2⟩ := y
    change a = c at h1
    change m1 = m2 at h2
    subst h1; subst h2; rfl
  have hmAt : ∀ f, (restBootAt b k).mem.lookup f = (memBoot b).lookup f ∨
      ((restBootAt b k).mem.lookup f = none ∧ f ∈ (bootSaved b).map (·.id)) := by
    intro f
    rw [show (restBootAt b k).mem = memBoot (b.take k) from rfl]
    cases hl : (memBoot (b.take k)).lookup f with
    | some mm =>
      exact Or.inl (memBoot_mono ps b _ (fun e he => List.mem_of_mem_take he) hndS
        (fun e he => hbcc e (List.mem_of_mem_take he)) f mm hl).symm
    | none =>
      cases hl' : (memBoot b).lookup f with
      | none => exact Or.inl rfl
      | some mm => exact Or.inr ⟨rfl, memBoot_some_mem ps b hbcc f mm hl'⟩
  have hnd' : ((bootSaved ([] ++ b)).map (·.id)).Nodup := by rw [List.nil_append]; exact hndS
  have hurl' : bootURLsOk ([] ++ b) := by rw [List.nil_append]; exact hurl
  obtain ⟨hb1, hm1⟩ := bootFold_at ps b hndS [] b (fun e he => he) hall hnd' hurl'
    ⟨restBootBk, ∅⟩ (restBootAt b k) (bootInv_start ps) rfl hmAt
  obtain ⟨hb2, hm2⟩ := bootFold_at ps b hndS [] b (fun e he => he) hall hnd' hurl'
    ⟨restBootBk, ∅⟩ (restBoot b) (bootInv_start ps) rfl (fun f => Or.inl rfl)
  unfold restModelAt restModel
  rw [List.foldl_append, List.foldl_append, List.foldl_map, List.foldl_map]
  congr 1
  exact hext _ _ (hb1.trans hb2.symm) (GMap.ext fun f => (hm1 f).trans (hm2 f).symm)

/-- **`membership.clusterImageOk_restModel.spec`, proved** (crk-noax, 2026-12-05; a trust-boundary
axiom until then): the committed log extends the boot log (`srvRaftLogInv`'s `srvRLogLb` of it, the
lengths), so it is `boot ++ R` with `R`'s entries above `0` (`srvIdxOkW`), and
`restModel_clusterImageOk` applies. Neither the cluster nor its members are needed. -/
theorem membership.clusterImageOk_restModel_holds :
    membership.clusterImageOk_restModel.spec (GF := GF) (hG := hG) := by
  intro c γ c0 L L' hpre hc0 _hLL hbl hcc _hbcc hver _k0 mem _hkeys
  subst hc0
  iintro #_Hrc #Hinv #HL' Hmem
  ihave #Hinv' := Hinv
  iunfold srvRaftLogInv at Hinv'
  icases Hinv' with ⟨-, #Hcl, -, -, -, #Hb, %Hvs0⟩
  iunfold srvClusterOk at Hcl
  icases Hcl with ⟨-, -, -, -, -, -, -, -, -, %Hurl, -, -, %Hbcc0⟩
  ihave %Hpfx := srvRLogLb_prefix γ _ L' $$ [Hb HL']
  · iframe Hb HL'
  ihave %Hidx := srvRLogLb_idx γ L' $$ HL'
  isplitl [Hmem]
  · iexact Hmem
  ipureintro
  have hps := Hvs0.2.2.1
  have hnd := Hvs0.2.1
  have hbcc : ∀ e ∈ γ.raft.boot, ∀ cc, ccDecodeV1 e.Data' = some cc →
      ccAddOk (GMap.listToSet γ.raft.vs) cc := fun e he cc hd => Hbcc0 e he cc hd
  have hidxL : ∀ e ∈ L', 0 < uint.Z e.index := by
    intro e he
    obtain ⟨k, hk, hke⟩ := List.getElem_of_mem he
    have := (Hidx k e (by rw [← hke]; exact List.getElem?_eq_getElem hk)).1
    word
  rcases Hpfx with hR | hR
  · obtain ⟨R, rfl⟩ := hR
    exact restModel_clusterImageOk γ.raft.vs γ.raft.boot R hps hnd Hurl hbcc
      (fun e he ht cc hd => hcc e (List.mem_append_right _ he) ht cc hd)
      (fun e he => hver e (List.mem_append_right _ he))
      (fun e he => hidxL e (List.mem_append_right _ he))
  · have hL' : L' = γ.raft.boot.map EntryModel.ofM ++ [] := by
      rw [List.append_nil]
      exact hR.eq_of_length (Nat.le_antisymm hR.length_le (by rw [List.length_map]; exact hbl))
    subst hL'
    exact restModel_clusterImageOk γ.raft.vs γ.raft.boot [] hps hnd Hurl hbcc
      (fun e he => by cases he) (fun e he => by cases he) (fun e he => by cases he)

end lemmas

end EtcdGrove
end Perennial
