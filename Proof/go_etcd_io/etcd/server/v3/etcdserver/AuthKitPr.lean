/- Lean-first (no Rocq counterpart).

**`authKitWin` at the server's `Pr`** (I-L; G1, D67 lead 19, reworked by lead 22, 2026-12-13): `NewAuthStore`'s writes
keep `srvPr` (`srvPr_authKitWin`). `CreateAuthBuckets` creates the auth buckets empty where absent, which changes
neither `restImg` arm (`restImg_crAuth`); the first commit writes the revision `1` at a view whose `auth` bucket decodes
the revision `0`, which no image holds (an image's auth state has revision at least 1, `kvRaftOfOn_rev_pos`), so the
view is in the boot window, its `auth` bucket empty, and the write leaves `authBoot` (`restImg_saveRev1`). The kit at
`Pr` (`authStoreKitP`, `authKitWin`, `authSrvTPAtP`) is defined in `AuthSrv`, generically in `Pr`.

Defs tier. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthSrv
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvPrFinalize
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthTie

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3 go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section pure
variable [GooseExts]

/-- I-L. **The mode-`on` model never lowers the auth state's order** (`srvAuthAtLog_ord` for any start). -/
theorem kvRaftOfOn_ord (c₀ : w64) (ch : apply.Chain) :
    ∀ (A : List EntryModel) (s : OnState), authOrd s.1 ≤ authOrd (kvRaftOfOn c₀ ch s A).1
  | [], _ => Nat.le_refl _
  | m :: A, s => by
    have hstep : authOrd s.1 ≤ authOrd (kvEntryOn c₀ ch s m).1 := by
      by_cases ha : admEntry c₀ s.1 m
      · obtain ⟨ht, hd, rq, hdec, hv, hk, -, hne⟩ := ha
        rw [kvEntryOn_admin c₀ ch s m rq ht hd hdec hv hk]
        exact Nat.le_of_lt (adminNext_ord rq s.1 hne)
      · rw [kvEntryOn_fst_of_not_adm c₀ ch s m ha]; exact Nat.le_refl _
    exact Nat.le_trans hstep (kvRaftOfOn_ord c₀ ch A (kvEntryOn c₀ ch s m))

/-- I-L. **An image's auth state has revision at least 1**: the mode-`on` model from the start's state. -/
theorem kvRaftOfOn_rev_pos (c₀ : w64) (ch : apply.Chain) (s : OnState) (A : List EntryModel)
    (h0 : s.1 = srvAuthSt0) : 1 ≤ (kvRaftOfOn c₀ ch s A).1.revision := by
  have h := kvRaftOfOn_ord c₀ ch A s
  rw [h0] at h
  unfold authOrd at h
  have hb : (if (kvRaftOfOn c₀ ch s A).1.enabled = true then 1 else 0) ≤ 1 := by
    split <;> omega
  simp only [srvAuthSt0, auth.bump, auth.bootState, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h hb ⊢
  omega

theorem bootRestView_auth : bootRestView.lookup go!"auth" = some authBoot := by
  simp [bootRestView, authBucketsAfter, GMap.lookup_insert_eq_iff]

/-- Every bucket of `v'` is `v`'s, or an auth bucket absent from `v` and created empty (`CreateAuthBuckets`). -/
def crKeep (v v' : GMap GoString backend.BktData) : Prop :=
  ∀ n, v'.lookup n = v.lookup n ∨ (n ∈ authReal.authBktL ∧ v.lookup n = none ∧ v'.lookup n = some ∅)

theorem crKeep_rbCr {v v' : GMap GoString backend.BktData} {m : GoString} (hm : m ∈ authReal.authBktL)
    (h : crKeep v v') : crKeep v (authReal.rbCr v' m) := by
  intro n
  unfold authReal.rbCr
  by_cases e : m = n
  · subst e
    rw [GMap.lookup_insert]
    rcases h m with h1 | ⟨-, h2, h3⟩
    · rw [h1]
      rcases hv : v.lookup m with _ | b
      · exact Or.inr ⟨hm, rfl, rfl⟩
      · exact Or.inl rfl
    · rw [h3]; exact Or.inr ⟨hm, h2, rfl⟩
  · rw [GMap.lookup_insert_ne _ _ e]; exact h n

/-- I-L. **`CreateAuthBuckets` keeps `restImg`**: the auth buckets created empty where absent. -/
theorem restImg_crAuth {γr : ReadNames} {k0 : Nat} {A : List EntryModel} {v : GMap GoString backend.BktData}
    (hv : restImg γr k0 A v) : restImg γr k0 A (authReal.crAuth v) := by
  have hl : crKeep v (authReal.crAuth v) := by
    have hm : ∀ i, i < 3 → authReal.crNames.getD i [] ∈ authReal.authBktL := by
      intro i hi
      rcases i with _ | _ | _ | i
      · simp [authReal.crNames, authReal.authBktL, authReal.authBI_name]
      · simp [authReal.crNames, authReal.authBktL, authReal.authUsersBI_name]
      · simp [authReal.crNames, authReal.authBktL, authReal.authRolesBI_name]
      · omega
    show crKeep v (authReal.rbCr (authReal.rbCr (authReal.rbCr v (authReal.crNames.getD 0 []))
      (authReal.crNames.getD 1 [])) (authReal.crNames.getD 2 []))
    exact crKeep_rbCr (hm 2 (by omega)) (crKeep_rbCr (hm 1 (by omega)) (crKeep_rbCr (hm 0 (by omega))
      (fun n => Or.inl rfl)))
  have hgd : ∀ n, ((authReal.crAuth v).lookup n).getD ∅ = (v.lookup n).getD ∅ := by
    intro n; rcases hl n with h | ⟨-, h0, h1⟩
    · rw [h]
    · rw [h0, h1]; rfl
  rcases hv with ⟨⟨f, hf, hD⟩, ha⟩ | ⟨hA, hpre, hc0, hb⟩
  · left
    refine ⟨⟨f, hf, fun n hn hna => ?_⟩, ?_⟩
    · rcases hl n with h | ⟨hn', -, -⟩
      · rw [h]; exact hD n hn hna
      · exfalso; apply hna
        simp only [authReal.authBktL, List.mem_cons, List.not_mem_nil, _root_.or_false] at hn'
        simp only [auth.authBkts]; rcases hn' with rfl | rfl | rfl <;> simp
    · have hdo : authDataOf (authReal.crAuth v) = authDataOf v := by
        unfold authDataOf; rw [hgd, hgd, hgd]
      unfold authBucketsAt at ha ⊢
      rw [hdo]; exact ha
  · right
    refine ⟨hA, hpre, hc0, fun n hn => ?_⟩
    rcases hl n with h | ⟨-, -, h1⟩
    · rw [h]; exact hb n hn
    · rw [h1]; exact bootBkOk_created n

/-- I-L. **The first commit's write keeps `restImg`**: at a view whose `auth` bucket decodes the revision `0`
(`authAt` at a state of revision `0`), writing the revision `1`. -/
theorem restImg_saveRev1 {γr : ReadNames} {k0 : Nat} {A : List EntryModel} {v : GMap GoString backend.BktData}
    {st : auth.AuthState} {x : w64} (hst : authReal.authAt st (backend.bktOf v go!"auth")) (h0 : st.revision = 0)
    (hx : uint.nat x = 1) (hv : restImg γr k0 A v) :
    restImg γr k0 A (authReal.rbWr v (authReal.authWrRb (.saveRev x))) := by
  have h1 : uint.nat (schema.revisionOf ⟨backend.bktOf v go!"auth", ∅, ∅⟩) = 0 := hst.2.1.trans h0
  have hx1 : x = W64 1 := by word
  subst hx1
  rcases hv with ⟨-, ha⟩ | ⟨hA, hpre, hc0, hb⟩
  · exfalso
    have hpos : 1 ≤ (srvImgModelOn γr A).2.2.2.2.revision :=
      kvRaftOfOn_rev_pos _ _ _ A rfl
    have hlt := ha.2
    have hr : (backend.bktOf v go!"auth").lookup schema.authRevisionKey =
        some (u64Be (W64 (srvImgModelOn γr A).2.2.2.2.revision)) := ha.1.2.2.1
    have hdec : schema.revisionOf ⟨backend.bktOf v go!"auth", ∅, ∅⟩ =
        W64 (srvImgModelOn γr A).2.2.2.2.revision := by
      unfold schema.revisionOf; simp only [hr, beToU64_u64Be]
    rw [hdec] at h1
    word
  · right
    refine ⟨hA, hpre, hc0, ?_⟩
    have hbk : backend.bktOf v go!"auth" = ∅ := by
      rcases hb go!"auth" (by decide) with h | h | h
      · unfold backend.bktOf; rw [h]; rfl
      · unfold backend.bktOf; rw [h]; rfl
      · exfalso
        rw [bootRestView_auth] at h
        have hA' : backend.bktOf v go!"auth" = authBoot := by unfold backend.bktOf; rw [h]; rfl
        rw [hA'] at h1
        simp [schema.revisionOf, authBoot, schema.authRevisionKey, beToU64_u64Be, GMap.lookup_insert_eq_iff] at h1
    show bootWinOk (v.insert go!"auth" (((v.lookup go!"auth").getD ∅).insert schema.authRevisionKey (u64Be (W64 1))))
    have hbk' : (v.lookup go!"auth").getD ∅ = ∅ := hbk
    rw [hbk']
    apply bootWinOk_insert hb
    right; right
    rw [bootRestView_auth]
    rfl

end pure

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- I-L. `authKitWin` at the server's `Pr` (`restImg_crAuth`, `restImg_saveRev1`), at the same prefix and counter
half. -/
theorem srvPr_authKitWin (γr : ReadNames) (k0 : Nat) (γls : GName) :
    ⊢ authKitWin (GF := GF) (srvPr γr k0 γls) := by
  iunfold authKitWin
  isplitr
  · iunfold authReal.crRight
    iintro !> %v0 HP
    iunfold srvPr at HP
    icases HP with ⟨%A, Hlb, Hls, %hA⟩
    imodintro
    iunfold srvPr
    iexists A
    iframe Hlb Hls
    ipureintro
    exact restImg_crAuth hA
  iunfold saveRight
  iintro !> %st %x %h0 %hx
  iunfold authReal.RbA_Pr
  iintro %v0 %hst HP
  iunfold srvPr at HP
  icases HP with ⟨%A, Hlb, Hls, %hA⟩
  imodintro
  iunfold srvPr
  iexists A
  iframe Hlb Hls
  ipureintro
  exact restImg_saveRev1 hst h0 hx hA

end defs

end EtcdGrove
end Perennial
