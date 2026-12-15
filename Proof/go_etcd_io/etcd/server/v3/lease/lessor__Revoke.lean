/-
Proof of `Spec/go_etcd_io/etcd/server/v3/lease/lessor__Revoke.lean`. Lean-first (no Rocq
counterpart). (Strict M1, 2026-11-06: the store's half over mvcc's API: `rd()` by `mvccDeleter`
at the caller's begin update, the deletes by `Txn.DeleteRange.contract` at the transaction's
dynamic type (`shapes.law`; each a key of the state, `txn.logOk_of_del`), `le.b.BatchTx()` over
`mvccBackend_isBackend.law`, the record's delete by `mvccTxn_leaseDelete.law`, which gives `End`'s
triple, run at the caller's end update; the lessor's half as before.)
-/
module

public import Spec.go_etcd_io.etcd.server.v3.lease.lessor__Revoke
public import Spec.go_etcd_io.etcd.server.v3.lease.Lease__Keys
public import Spec.sort.StringSlice__Sort
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.UnsafeDeleteLease
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__BatchTx
public import Proof.go_etcd_io.etcd.server.v3.lease.LessorLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.ApiLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.SoleWriter
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.LeaseItems
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.BucketLemmas
public import Batteries.Data.List.Perm
public import Proof.go_etcd_io.etcd.server.v3.lease.LessorTimeTie

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.lease lease mvcc.api

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.Assumptions]
variable [mvcc_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- A delete spends the transaction's open batch and leaves only its End
contract. The cell and the final callback depend on the installed backend. -/
abbrev lease.lessor.Revoke.deleteAt (Own : mvcc.KBReal → IProp GF → backend.Data → IProp GF)
    (Close : GoString → IProp GF → IProp GF → IProp GF) : Prop :=
  ∀ (tw : GoInterfaceOk) γ trace σ pend (q : Qp) (bk : mvcc.KBReal) (Pk : IProp GF) (t : Loc)
    (b : GoInterface) (key : GoSlice) (k : GoString) (dq : DFrac)
    (r : GMap GoString backend.BktData) (Φ : val → IProp GF),
  £ 1 ∗ mvccTxn (GF := GF) (GoInterface.ok tw) γ trace (.write σ pend) ∗ mvccBackend γ q (etcdStorage bk) Pk ∗
    backend.bF go!"batchTx" bk.be ↦□ t ∗
    globalAddr go_etcd_io.etcd.server.v3.storage.schema.Lease ↦□ b ∗ key ↦*{dq} k ∗
    Own bk Pk r ∗
    ▷ (mvccBackend γ q (etcdStorage bk) Pk -∗ key ↦*{dq} k -∗ Own bk Pk (mvcc.rbDel r mvcc.leaseName k) -∗
        (∀ (Q Z : IProp GF) (Ψ : val → IProp GF),
          isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
              mvccBackend γ q (etcdStorage bk) Pk ∗ (Q -∗ Close k Pk Z) ∗
              AU <{ ∃∃ (σ1 : MvccState), mvccState γ σ1 }> @ ⊤ \ ↑mvccN, ∅
                <{ ⌜σ1 = σ⌝ ∗ mvccState γ (σ1.notify pend) ∗ ⧖ (mvcc.logCh (σ1.log ++ [pend])), COMM
                    AU <{ ∃∃ (σ2 : MvccState), mvccState γ σ2 }> @ ⊤ \ ↑mvccN, ∅
                      <{ ⌜σ2 = σ.notify pend⌝ ∗ mvccState γ σ2.commitPending, COMM Q }> }> -∗
            ▷ (mvccReaders γ 1 ∗ mvccBackend γ q (etcdStorage bk) Pk ∗ Z -∗ Ψ #()) -∗
            WP (App (Val #(methods tw.ty go!"End" tw.v)) (Val #())) {{ Ψ }}) -∗ Φ #()) ⊢
  WP (App (App (Val #(methods (go.GoType.PointerType
      go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered.ty) go!"UnsafeDelete" #t))
      (Val #b)) (Val #key)) {{ Φ }}

/-- The lessor passes the caller's closing resource from the commit to End.
A missing lease leaves the original cell and hook precondition untouched. -/
abbrev lease.lessor.Revoke.specAt (Own : mvcc.KBReal → IProp GF → backend.Data → IProp GF)
    (Close : GoString → IProp GF → IProp GF → IProp GF) : Prop :=
  ∀ (lp : Loc) (γ : MvccName) (id : w64) (rd : GoFunc) (q : Qp) (B : mvcc.KBReal) (P : IProp GF)
    (f : GoFunc) (σ₀ : MvccState) (L : List w64) (r : GMap GoString backend.BktData)
    (Pre Q Y : IProp GF) (w : Option lease.LWin),
  let γl := mvccLeases γ
  let dels := mvcc.leaseDels (mvcc.stateAfter σ₀.log) id
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
      lease.lessorInv lp γl ∗ lease.lessorRevocable γl ∗ mvccReaders γ 1 ∗
      lease.rdOwn γl rd ∗ mvccDeleter rd γ ∗
      mvccBackend γ q B P ∗ hookIs B f ∗ Pre ∗ mvcc.api.hookRun P f Pre Q (mvcc.api.storageBL B) ∗
      ⌜σ₀.pending = none ∧ (mvcc.stateAfter σ₀.log).length ≤ 2 ^ 62 ∧
        MvccReachable σ₀ ∧ σ₀.log.length + 3 ≤ 2 ^ 63⌝ ∗
      (if decide (id ∈ L) then
        srvApi.auBegin γ σ₀ iprop(lease.winWit γl w (mvcc.leaseItemsOf (mvcc.stateAfter (mvcc.commitLog σ₀.log dels))) -∗
          Q -∗ srvApi.auEnd γ σ₀ dels (Close (u64Le id).reverse P Y))
       else iprop(True)) ∗
      lease.leaseOwnW γl L (mvcc.leaseItemsOf (mvcc.stateAfter σ₀.log)) w ∗ lease.leaseRevokers γl L ∗
      Own B P r ∗ ⌜mvcc.leaseParams B.P⌝ ∗ lease.lessorBeOn lp B.be ∗
      ⌜lease.winDrops w (mvcc.leaseItemsOf (mvcc.stateAfter σ₀.log))
        (fun it => (mvcc.leaseItemsOf (mvcc.stateAfter σ₀.log)).lookup it = some id)⌝ }}
    (App (Val (lp @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.lease.lessor.ty
      @!! go!"Revoke")) (Val #id))
  {{ (err : GoInterface), RET #err; mvccReaders γ 1 ∗ lease.rdOwn γl rd ∗
      mvccBackend γ q B P ∗
      lease.lessorBeOn lp B.be ∗
      ((⌜id ∉ L⌝ ∗
          (∃ e : GoInterfaceOk, globalAddr go_etcd_io.etcd.server.v3.lease.ErrLeaseNotFound ↦□
            GoInterface.ok e ∗ ⌜err = GoInterface.ok e⌝) ∗
          Pre ∗
          lease.leaseOwnW γl L (mvcc.leaseItemsOf (mvcc.stateAfter σ₀.log)) w ∗ lease.leaseRevokers γl L ∗
          Own B P r) ∨
       (⌜id ∈ L ∧ err = GoInterface.nil⌝ ∗ Y ∗
          lease.leaseOwnW γl (L.filter (· != id))
            (mvcc.leaseItemsOf (mvcc.stateAfter (mvcc.commitLog σ₀.log dels))) w ∗
          lease.leaseRevokers γl (L.filter (· != id)) ∗
          Own B P
            (mvcc.rbDel r mvcc.leaseName (u64Le id).reverse))) }}

theorem lease.lessor.Revoke.wp_proofAt (Own : mvcc.KBReal → IProp GF → backend.Data → IProp GF)
    (Close : GoString → IProp GF → IProp GF → IProp GF)
    (hKeys : lease.Lease.Keys.spec (GF := GF) (hG := hG))
    (hSort : sort.StringSlice.Sort.spec (GF := GF) (hG := hG))
    (hUDL : schema.UnsafeDeleteLease.spec (GF := GF) (hG := hG))
    (hBT : backend.backend.BatchTx.spec (GF := GF) (hG := hG))
    (hsh : mvcc.api.shapes.law (GF := GF) (hG := hG))
    (hisB : mvcc.api.mvccBackend_isBackend.law (GF := GF) (hG := hG))
    (hLD : lease.lessor.Revoke.deleteAt Own Close) :
    lease.lessor.Revoke.specAt Own Close := by
  intro lp γ id rd q B P f σ₀ L r Pre Q Y w
  dsimp only
  wp_start as ⟨#Hinv, #Hrev, Hrdr, Hro, Hrd, Hbk, #Hhook, HPre, Htr, %Hlen, Hau, Hown, Hrvk, Hrb, %Hlpar,
    Hbeon, %Hwd⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave Hli : (leaseInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hli with ⟨#Hnf, -, -, -, -, ⟨⟨%crv, #Hcrv, #Hcrvs⟩, -⟩, -, -⟩
  ihave #Hnf' := Hnf
  iunfold leaseErrVar at Hnf'
  icases Hnf' with ⟨%enf, #Henf, -⟩
  ihave #Hinv' := Hinv
  iunfold lessorInv at Hinv'
  icases Hinv' with ⟨%Hlp, #Hpin, #Hmu, #Hrdi⟩
  wp_auto
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply sync.RWMutex.wp_Lock_guard $$ [$Hmu] as ⟨Hlk, HR⟩
  iunfold lessorMu at HR
  icases HR with ⟨%lm, %im, %M, %I, %rd0, %L', Hlm, HM, Him, HI, Hrdf, Ha, Hg, %HL, #Hsz, #Hls, Hx, Hhist⟩
  iunfold leaseOwnW at Hown
  icases Hown with ⟨Hfr, Hcls⟩
  ihave %Hag := leaseFrag_agree (mvccLeases γ) _ _ _ _ $$ [$Hfr $Hg]
  subst Hag
  (try wp_auto)
  wp_apply (wp_map_lookup1 LeaseID.ty (go.GoType.PointerType Lease.ty) lm M id) $$ HM as HM
  cases hM : M.lookup id with
  | none =>
    -- not live: nothing changed
    have hnot : id ∉ L := by
      intro h; have := (HL id).1 h; rw [hM] at this; cases this
    simp only [Option.getD_none]
    (try wp_auto)
    wp_apply sync.RWMutex.wp_Unlock_guard $$ [$Hlk Hlm HM Him HI Hrdf Ha Hg Hx Hhist]
    · inext
      iunfold lessorMu
      iexists lm, im, M, I, rd0, L
      iframe
      iframe Hsz Hls
      ipureintro; exact HL
    (try wp_auto)
    iapply HΦ
    iframe Hrdr Hro Hbk Hbeon
    ileft
    iframe HPre Hrb Hrvk
    isplitr
    · ipureintro; exact hnot
    isplitr
    · iexists enf; iframe Henf; ipureintro; rfl
    iunfold leaseOwnW; iframe Hfr Hcls
  | some l =>
    simp only [Option.getD_some]
    have hidL : id ∈ L := (HL id).2 (by rw [hM]; rfl)
    ihave #Hlo := BigSepM.bigSepM_lookup hM $$ Hls
    ihave #Hlo' := Hlo
    iunfold isLeaseObj at Hlo'
    icases Hlo' with ⟨%Hnn, #Hlmu, -, -⟩
    simp only [Hnn, decide_false]
    -- the owner's closer of the lease (its element agrees with the lessor's map)
    iunfold leaseClosers at Hcls
    icases Hcls with ⟨%lp', %γga, %γcl, %C, %im', #Hp, %HC, Him', HI', %HIL, %HIS, Hcm, Hch⟩
    icases lessorAuth_pin (mvccLeases γ) 1 lp lp' L M γga γcl $$ [$Ha $Hp] with ⟨%Hlp', Hcl, Hback⟩
    subst Hlp'
    obtain ⟨l', hCl⟩ : ∃ l', C.lookup id = some l' := Option.isSome_iff_exists.1 ((HC id).1 hidL)
    icases closers_take (mvccLeases γ) γcl C id l' _ hCl $$ Hcm with ⟨Hcid, Hcw⟩
    iunfold closerAt at Hcid
    icases Hcid with ⟨He, Hio, Hslot⟩
    ihave %HMl := ghost_map_lookup $$ Hcl He
    rw [hM] at HMl
    injection HMl with HMl
    subst HMl
    -- the revokers' half of the element and the right to close `l.revokec`, kept until the end
    iunfold leaseRevokers at Hrvk
    icases Hrvk with ⟨%lp3, %γga3, %γcl3, %C3, #Hp3, %HC3, Hrs⟩
    ihave %Hpp := lessorPinG_agree _ lp lp3 γga γga3 γcl γcl3 $$ [$Hp $Hp3]
    obtain ⟨rfl, rfl, rfl⟩ := Hpp
    obtain ⟨l3, hC3l⟩ : ∃ l3, C3.lookup id = some l3 := Option.isSome_iff_exists.1 ((HC3 id).1 hidL)
    icases (BigSepM.bigSepM_delete (Φ := fun (i : w64) (x : Loc) =>
        iprop(ghostMapElem (GF := GF) γcl i (DFrac.own (1 : Qp).half) x ∗
          ∃ c : GoChan, lsF go!"revokec" x ↦□ c ∗ revokeCloser c)) hC3l).1 $$ Hrs
      with ⟨⟨Hre, %c, #Hrc, Hrcl⟩, Hrs⟩
    icombine He Hre gives %Hel
    obtain ⟨-, Hel⟩ := Hel
    subst Hel
    ihave Ha := Hback $$ %M Hcl
    (try wp_auto)
    wp_apply sync.RWMutex.wp_Unlock_guard $$ [$Hlk Hlm HM Him HI Hrdf Ha Hg Hx Hhist]
    · inext
      iunfold lessorMu
      iexists lm, im, M, I, rd0, L
      iframe
      iframe Hsz Hls
      ipureintro; exact HL
    -- `le.rd`, read with the deleter's owner's half: not `nil`
    iunfold rdOwn at Hro
    icases Hro with ⟨%lpr, #Hpinr, Hrof⟩
    ihave %Hlpr := lessorPin_agree (mvccLeases γ) lp lpr $$ [$Hpin $Hpinr]
    subst Hlpr
    iunfold mvccDeleter at Hrd
    icases Hrd with ⟨%Hrdnn, #Hrdt⟩
    (try wp_auto)
    simp only [Hrdnn, decide_false]
    (try wp_auto)
    -- `txn := le.rd()`: the watchable store's write transaction, the hook run on `Pre`
    -- the caller's begin update: a live lease's
    ihave Hau : srvApi.auBegin γ σ₀
        iprop(winWit (mvccLeases γ) w (mvcc.leaseItemsOf (mvcc.stateAfter (mvcc.commitLog σ₀.log
          (mvcc.leaseDels (mvcc.stateAfter σ₀.log) id)))) -∗
          Q -∗ srvApi.auEnd γ σ₀ (mvcc.leaseDels (mvcc.stateAfter σ₀.log) id) (Close (u64Le id).reverse P Y)) $$ [Hau]
    · simp only [hidL, decide_true, ↓reduceIte]; iexact Hau
    iunfold srvApi.auBegin at Hau
    wp_apply Hrdt $$ %q %B %P %Pre %Q %f
        %(fun σ => iprop(⌜σ = σ₀⌝ ∗
          (winWit (mvccLeases γ) w (mvcc.leaseItemsOf (mvcc.stateAfter (mvcc.commitLog σ₀.log
            (mvcc.leaseDels (mvcc.stateAfter σ₀.log) id)))) -∗
          Q -∗ srvApi.auEnd γ σ₀ (mvcc.leaseDels (mvcc.stateAfter σ₀.log) id) (Close (u64Le id).reverse P Y))))
        [$Hrdr $Hbk $Hhook $HPre $Htr $Hau] as %tw ⟨Hbk, ⟨%trace, %σ, Htx, %Hσ, Hend⟩, HQ⟩
    subst σ
    (try wp_auto)
    -- `keys := l.Keys()`: the keys the owner's item map puts on `id`
    wp_apply (hKeys (mvccLeases γ) l id (.owner (mvcc.leaseItemsOf (mvcc.stateAfter σ₀.log)))) $$ [$Hlo Hslot Hio]
      as %ksl %ks ⟨Hksl, Hpre, Hks, %Hksnd⟩
    · rw [keysPre_owner]; iframe Hio Hslot
    ihave Hpre : iprop(leaseItemsOwn l (mvcc.leaseItemsOf (mvcc.stateAfter σ₀.log)) id ∗
        sync.ownRWMutex (lsF go!"mu" l) (leaseItems (mvccLeases γ) l)) $$ [Hpre]
    · rw [← keysPre_owner]; iexact Hpre
    icases Hpre with ⟨Hio, Hslot⟩
    ihave %Hks0 : ⌜∀ k : GoString, k ∈ ks ↔
        (mvcc.leaseItemsOf (mvcc.stateAfter σ₀.log)).lookup (LeaseItem.mk k) = some id⌝ $$ [Hks]
    · rw [← keysPost_owner]; iexact Hks
    have Hks := And.intro Hks0 Hksnd
    ihave Hcm := Hcw $$ %(mvcc.leaseItemsOf (mvcc.stateAfter σ₀.log)) %(fun _ _ _ => Iff.rfl)
      [He Hio Hslot]
    · iunfold closerAt; iframe He Hio Hslot
    ihave Hown : leaseOwnW (mvccLeases γ) L (mvcc.leaseItemsOf (mvcc.stateAfter σ₀.log)) w $$ [Hfr Him' HI' Hcm Hch]
    · iunfold leaseOwnW; iframe Hfr
      iunfold leaseClosers
      iexists lp, γga, γcl, C, im'
      iframe Hp Him' HI' Hcm Hch
      ipureintro; exact ⟨HC, HIL, HIS⟩
    (try wp_auto)
    -- `sort.StringSlice(keys).Sort()`: the keys are keys of the state, so few enough
    have hkst : ∀ k ∈ ks, k ∈ (mvcc.stateAfter σ₀.log).map EtcdKv.key := by
      intro k hk
      have h := (Hks.1 k).1 hk
      rw [mvcc.leaseItemsOf_lookup] at h
      cases hf : mvcc.findKey k (mvcc.stateAfter σ₀.log) with
      | none => simp only [hf] at h; cases h
      | some kv =>
        exact List.mem_map.2 ⟨kv, List.mem_of_find?_eq_some hf, mvcc.findKey_key hf⟩
    have hkslen : ks.length ≤ 2 ^ 62 := by
      have h := (List.subperm_of_subset Hks.2 hkst).length_le
      rw [List.length_map] at h
      exact Nat.le_trans h Hlen.2.1
    ihave #Hsortpkg : isPkgInit (PROP := IProp GF) pkg_id.sort $$ []
    · iPkgInit
    wp_apply (hSort ksl ks) $$ [$Hksl] as %ks' ⟨Hksl, %Hperm, %Hsorted⟩
    · ipureintro; exact hkslen
    have hnd' : ks'.Nodup := (List.Perm.nodup_iff Hperm).1 Hks.2
    -- (R1) the sorted keys are the revocation's deletions
    have hD : mvcc.leaseDels (mvcc.stateAfter σ₀.log) id = ks'.map mvcc.Change.del := by
      rw [mvcc.leaseDelKeys_eq (mvcc.stateAfter_sorted σ₀.log) id ks' hnd'
        (fun k => (Hperm.mem_iff.symm).trans (Hks.1 k)) Hsorted]
      rfl
    -- the write transaction: an interface value meeting `TxnWrite`'s contracts (`shapes.law`)
    icases (persistent_entails_right (hsh.2.2.1 tw γ trace (.write σ₀ []))) $$ Htx with ⟨%Hsh, Htx⟩
    obtain ⟨tyX, vX, rfl, -, -, -, -, hDelC, -, -⟩ := Hsh
    have hreach : txn.Reach σ₀ := ⟨Hlen.2.2.1, Hlen.2.2.2⟩
    have hne : σ₀.log ≠ [] := by
      have h2 := txn.reach_len _ hreach.1
      intro h0; rw [h0] at h2; simp at h2
    ihave #Hnil : (slice.nil ↦*□ ([] : GoString) : IProp GF) $$ []
    · iapply (ownSlice_nil DFrac.discard)
    ihave %Hksl := ownSlice_len _ _ _ $$ Hksl
    -- `for _, key := range keys { txn.DeleteRange([]byte(key), nil) }`
    (try wp_auto)
    ihave IH : iprop(∃ (j : Nat) (kv0 : GoString),
        "Hri" ∷ i_ptr ↦ (W64 (j : Int) : w64) ∗ "Hk" ∷ key_ptr ↦ kv0 ∗
        "%Hj" ∷ ⌜j ≤ ks'.length⌝ ∗
        "Htx" ∷ mvccTxn (interface.mkOk tyX vX) γ trace
          (.write σ₀ ((ks'.take j).map mvcc.Change.del)) ∗
        "Hown" ∷ leaseOwnW (mvccLeases γ) L (mvcc.pendItems σ₀.log ((ks'.take j).map mvcc.Change.del)) w)
        $$ [i key Htx Hown]
    · iexists 0, _
      simp only [named, List.take_zero, List.map_nil]
      rw [show (W64 ((0 : Nat) : Int) : w64) = W64 0 from rfl,
        show mvcc.pendItems σ₀.log [] = mvcc.leaseItemsOf (mvcc.stateAfter σ₀.log) from rfl]
      iframe i key Htx Hown
      ipureintro; omega
    wp_for IH
    have hj : sint.Z (W64 (j : Int) : w64) = j := by
      have : j < 2 ^ 62 + 1 := by have := hkslen; have := Hperm.length_eq; omega
      unfold sint.Z W64
      rw [BitVec.toInt_ofInt_eq_self (by decide)
        (by rw [show (64 - 1 : Nat) = 63 from rfl]; omega)
        (by rw [show (64 - 1 : Nat) = 63 from rfl]; omega)]
    have hkslZ : sint.Z ksl.len = ks'.length := by
      have h1 := Hksl.1; have h2 := Hksl.2; word
    wp_if_destruct
    · -- `i < len(keys)`: `txn.DeleteRange([]byte(keys[i]), nil)`
      have hlt : sint.Z (W64 (j : Int) : w64) < sint.Z ksl.len := by
        first | exact Hif | (have := go.intoVal_inj Hif; simpa using this)
      have hjlt : j < ks'.length := by rw [hj, hkslZ] at hlt; omega
      obtain ⟨kj, hkj⟩ : ∃ kj, ks'[j]? = some kj := ⟨_, List.getElem?_eq_getElem hjlt⟩
      have Hbnd : 0 ≤ sint.Z (W64 (j : Int) : w64) ∧ sint.Z (W64 (j : Int) : w64) < sint.Z ksl.len :=
        ⟨by rw [hj]; omega, hlt⟩
      simp only [Hbnd, _root_.and_self, ite_true]
      have hjN : (sint.Z (W64 (j : Int) : w64)).toNat = j := by rw [hj]; rfl
      wp_apply wp_load_slice_index ksl (sint.Z (W64 (j : Int) : w64)) ks' (DFrac.own 1) kj Hbnd.1
        $$ [$Hksl] as Hksl
      · ipureintro; rw [hjN]; exact hkj
      (try wp_auto)
      wp_apply (wp_string_to_bytes kj) as %ksb ⟨Hksb, -⟩
      imod ownSlice_persist _ _ _ $$ Hksb with #Hksb
      (try wp_auto)
      -- the key is in the pending state: on the lease, not deleted yet
      have hkjks : kj ∈ ks := Hperm.mem_iff.2 (List.mem_of_getElem? hkj)
      have hnot : kj ∉ ks'.take j := by
        intro hin
        obtain ⟨j', hj', hget⟩ := List.mem_iff_getElem.1 hin
        rw [List.getElem_take] at hget
        rw [List.length_take] at hj'
        have h1 : ks'[j']? = ks'[j]? := by
          rw [List.getElem?_eq_getElem (by omega), hget, hkj]
        have := (List.Nodup.getElem?_inj (by omega) hnd').1 h1
        omega
      have hpres : (mvcc.findKey kj (mvcc.applyChanges (W64 (σ₀.log.length : Int)) (mvcc.stateAfter σ₀.log)
          ((ks'.take j).map mvcc.Change.del))).isSome := by
        rw [mvcc.findKey_applyChanges_dels _ _ _ _ hnot]
        have h := (Hks.1 kj).1 hkjks
        rw [mvcc.leaseItemsOf_lookup] at h
        cases hf : mvcc.findKey kj (mvcc.stateAfter σ₀.log) with
        | none => simp only [hf] at h; cases h
        | some _ => rfl
      -- `txn.DeleteRange([]byte(key), nil)`: the key alone (a key of the state, the log before
      -- the delete well formed: `txn.logOk_of_del`)
      wp_apply (hDelC γ trace σ₀ ((ks'.take j).map mvcc.Change.del) ksb slice.nil kj [] L w)
        $$ [$Htx $Hksb $Hnil $Hown] as %n %rv ⟨Htx, Hown, -, %Hlwf'⟩
      · -- the window drops the key: it is on the lease, not deleted yet
        ipureintro
        intro v hv it hsel hne
        have hk : it.Key' = kj := by
          simpa [mvcc.delSel] using hsel
        have hit : it = LeaseItem.mk kj := by cases it; simp at hk; subst hk; rfl
        subst hit
        refine Hwd v hv _ ?_ (by rw [(Hks.1 kj).1 hkjks]; simp)
        exact (Hks.1 kj).1 hkjks
      have hok' := txn.logOk_of_del σ₀ _ _ hreach Hlwf'.1 Hlwf'.2
      have hdk : mvcc.delKeys σ₀.log ((ks'.take j).map mvcc.Change.del) true kj [] = [kj] := by
        rw [txn.delKeys_eq σ₀.log _ hok' hne]
        unfold txn.srvSel txn.srvInRange
        simp only [↓reduceIte]
        rw [mvcc.filter_key_sorted kj _ (mvcc.applyChanges_sorted _ _ (mvcc.stateAfter_sorted σ₀.log)),
          if_pos hpres]
      try rw [show decide ((slice.nil : GoSlice) = slice.nil) = true from decide_eq_true rfl]
      rw [hdk]
      (try wp_auto)
      wp_for_post
      iframe
      iexists (j + 1), kj
      simp only [named]
      rw [List.take_add_one, hkj, Option.toList_some, List.map_append, List.map_singleton]
      rw [show (W64 ((j + 1 : Nat) : Int) : w64) = W64 (j : Int) + W64 1 by
        rw [← mvcc.W64_add_one]; simp]
      iframe
      ipureintro; omega
    · -- every key deleted
      have hge : ¬ sint.Z (W64 (j : Int) : w64) < sint.Z ksl.len := by
        first | exact Hif | exact fun h => Hif (by rw [decide_eq_true h])
      have hjeq : j = ks'.length := by rw [hj, hkslZ] at hge; omega
      subst hjeq
      rw [List.take_length]
      -- (item 7b F3) the owner's window witness at the items it commits
      imod (win_wit (mvccLeases γ) L _ w ⊤ (by simp)) $$ [$Hrdi $Hown] with ⟨Hown, #Hwit⟩
      -- the second critical section: the lessor's map still has `l` at `id` (the revokers' half)
      wp_apply sync.RWMutex.wp_Lock_guard $$ [$Hmu] as ⟨Hlk, HR⟩
      iunfold lessorMu at HR
      icases HR with ⟨%lm2, %im2, %M2, %I2, %rd2, %L2, Hlm, HM, Him, HI, Hrdf, Ha, Hg, %HL2, #Hsz2, #Hls2, Hx,
        %γrl, %hsl, #Hprl, Hhl, %Hlastl⟩
      iunfold leaseOwnW at Hown
      icases Hown with ⟨Hfr, Hcls⟩
      ihave %Hag := leaseFrag_agree _ _ _ _ _ $$ [$Hfr $Hg]
      subst Hag
      iunfold leaseClosers at Hcls
      icases Hcls with ⟨%lp4, %γga4, %γcl4, %C4, %im4, #Hp4, %HC4, Him4, HI4, %HIL4, %HIS4, Hcm,
        %γr, %hs, %Sm, #Hpr, Ho, %Hlast, HSo, Hwo⟩
      ihave %Hpp := lessorPinG_agree _ lp lp4 γga γga4 γcl γcl4 $$ [$Hp $Hp4]
      obtain ⟨rfl, rfl, rfl⟩ := Hpp
      -- the owner's and the lock's last snapshots agree: the lessor's map is the closers'
      ihave %Hr := lessorPinR_agree _ γr γrl $$ [$Hpr $Hprl]
      subst Hr
      ihave %Hh := monoListAuthOwn_agree γr.1 _ _ hs hsl $$ Ho Hhl
      obtain ⟨-, rfl⟩ := Hh
      obtain ⟨T, Hlast⟩ := Hlast
      obtain ⟨Tl, Hlastl⟩ := Hlastl
      rw [Hlast] at Hlastl
      injection Hlastl with Hlastl
      injection Hlastl with hCM hIM
      injection hIM with hIM hTM
      subst hCM hIM hTM
      icases lessorAuth_pin _ 1 lp lp L C4 γga γcl $$ [$Ha $Hp] with ⟨-, Hcl, Hback⟩
      obtain ⟨l4, hC4l⟩ : ∃ l4, C4.lookup id = some l4 :=
        Option.isSome_iff_exists.1 ((HC4 id).1 hidL)
      icases (BigSepM.bigSepM_delete (Φ := fun i x => closerAt (GF := GF) (mvccLeases γ) γcl
          (mvcc.pendItems σ₀.log (ks'.map mvcc.Change.del)) i x) hC4l).1 $$ Hcm with ⟨Hc4, Hcm⟩
      iunfold closerAt at Hc4
      icases Hc4 with ⟨He4, -, -⟩
      icombine He4 Hre gives %Hel4
      obtain ⟨-, Hel4⟩ := Hel4
      subst Hel4
      ihave %HM2l := ghost_map_lookup $$ Hcl He4
      ihave He : ghostMapElem (GF := GF) γcl id (DFrac.own 1) l4 $$ [He4 Hre]
      · have h := (ghostMapElem_fractional (GF := GF) id γcl l4).fractional (1 : Qp).half (1 : Qp).half
        rw [Qp.half_add_half] at h
        iapply h.2; iframe
      imod ghost_map_delete $$ Hcl He with Hcl
      ihave Ha := Hback $$ %(C4.delete id) Hcl
      imod lessor_live_revoke _ lp L (C4.delete id) id $$ [$Ha $Hg $Hfr] with ⟨Ha, Hg, Hfr⟩
      iunfold lessorExtra at Hx
      icases Hx with ⟨%dc, %np, %h, %hx, %bl, Hdc, Hnp, Hnot, Hh, Hhq, Hcp, Hmeta, Hbl, Hdt, #Hstr, Htm⟩
      icases (BigSepM.bigSepM_delete (Φ := fun i x => leaseMeta (GF := GF) (mvccLeases γ) i x 1) HM2l).1 $$ Hmeta
        with ⟨Hml, Hmeta⟩
      iunfold leaseMeta at Hml
      icases Hml with ⟨#HID, -, -, -, ⟨%e, %oa, -, -, Hxe⟩, -⟩
      -- (milestone 2d) the lease's record goes with it
      imod (lessorTimeMuT_delete (GF := GF) _ C4 dc id (xv e)) $$ [$Htm $Hxe] with Htm
      iunfold lessorBeOn at Hbeon
      icombine Hbl Hbeon gives %Hbb
      subst Hbb
      (try wp_auto)
      -- `delete(le.leaseMap, l.ID)`
      wp_apply (wp_mapDelete lm2 C4 id LeaseID.ty (go.GoType.PointerType Lease.ty)) $$ HM as HM
      -- `le.b.BatchTx()`: the backend's batch transaction (`mvccBackend_isBackend.law`)
      ihave ⟨#HisB, Hbk⟩ := (persistent_entails_right (hisB γ q B P)) $$ Hbk
      icases HisB with ⟨%PrB, #HisB⟩
      (try wp_auto)
      wp_apply (lc := 1) (hBT B.γB B.P (mvccW B.gx) P PrB B.be) $$ [$HisB] as %t #Hfld
      (try wp_auto)
      -- `schema.UnsafeDeleteLease(tx, &leasepb.Lease{ID: l.ID})`: the record's delete inside the
      -- write transaction (`mvccTxn_leaseDelete.law`), which leaves it able only to end
      ihave #Hsch : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
      · iPkgInit
      ihave Hsi : (go_etcd_io.etcd.server.v3.storage.schema.schemaInit : IProp GF) $$ []
      · iapply isPkgInit_access $$ Hsch
      icases Hsi with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨%bL, #HLeaseG, -⟩, -⟩
      wp_apply (hUDL ⟨go.GoType.PointerType
          go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered.ty, #t⟩ «$a1_ptr» (DFrac.own 1) _ bL
          iprop(£ 1 ∗ mvccTxn (interface.mkOk tyX vX) γ trace (.write σ₀ (ks'.map mvcc.Change.del)) ∗
            mvccBackend γ q B P ∗ Own B P r)
          iprop(mvccBackend γ q B P ∗
            Own B P (mvcc.rbDel r mvcc.leaseName (u64Le id).reverse) ∗
            (∀ (Q' Z' : IProp GF) (Ψ : val → IProp GF),
              isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
                  mvccBackend γ q B P ∗ (Q' -∗ Close (u64Le id).reverse P Z') ∗
                  AU <{ ∃∃ (σ1 : MvccState), mvccState γ σ1 }> @ ⊤ \ ↑mvccN, ∅
                    <{ ⌜σ1 = σ₀⌝ ∗ mvccState γ (σ1.notify (ks'.map mvcc.Change.del)) ∗
                        ⧖ (mvcc.logCh (σ1.log ++ [ks'.map mvcc.Change.del])), COMM
                        AU <{ ∃∃ (σ2 : MvccState), mvccState γ σ2 }> @ ⊤ \ ↑mvccN, ∅
                          <{ ⌜σ2 = σ₀.notify (ks'.map mvcc.Change.del)⌝ ∗
                              mvccState γ σ2.commitPending, COMM Q' }> }> -∗
                ▷ (mvccReaders γ 1 ∗ mvccBackend γ q B P ∗ Z' -∗ Ψ #()) -∗
                WP (App (Val #(methods tyX go!"End" vX)) (Val #())) {{ Ψ }})))
        $$ [$«$a1» $Hlc1 $Htx $Hbk $Hrb] as ⟨-, Hbk, Hrb, HEnd⟩
      · iframe HLeaseG
        iintro !> %key %Φ' !> ⟨#Hkey, Hlc, Htx, Hbk, Hrb⟩ HΦ'
        iapply (hLD ⟨tyX, vX⟩ γ trace σ₀ _ q B P t bL key _ DFrac.discard r Φ')
        iframe Hlc Htx Hbk Hfld HLeaseG Hkey Hrb
        inext
        iintro Hbk - Hrb HEnd
        iapply HΦ'
        iframe
      -- `txn.End()`: the deletes committed at the caller's end update, which takes the hook's `Q`
      -- and gives the batch lock's invariant back ((S))
      ihave #Hmpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc $$ []
      · iPkgInit
      ihave Hend := Hend $$ [Hwit] HQ
      · rw [hD, ← txn.pendItems_commitLog]; iexact Hwit
      rw [hD]
      iunfold srvApi.auEnd at Hend
      -- ((O5), (S)) the batch lock's invariant from the commit's result: the identity update
      ihave HP : iprop(Close (u64Le id).reverse P Y -∗ Close (u64Le id).reverse P Y) $$ []
      · iintro H; iexact H
      wp_apply HEnd $$ %(Close (u64Le id).reverse P Y) %Y [$Hmpkg $Hbk $HP $Hend] as ⟨Hrdr, Hbk, HY⟩
      -- `leaseRevoked.Inc()`
      iunfold counterSpec at Hcrvs
      icases Hcrvs with #Hcrvs
      wp_apply Hcrvs
      (try wp_auto)
      -- the deferred `le.mu.Unlock()`: the lessor without the lease
      have hfilt : ∀ x : w64, x ∈ L.filter (· != id) ↔ x ∈ L ∧ x ≠ id := by
        intro x; simp [List.mem_filter]
      -- the history: the snapshot without the lease appended
      iapply fupd_wp
      -- (the lease-grant plan's D2) the lessor revocable: its history need not be monotone
      ihave %Hmode := lessorModeIs_pin _ false γr $$ [$Hrev $Hpr]
      have hIL5 : ∀ (it : LeaseItem) (id' : w64),
          (mvcc.pendItems σ₀.log (ks'.map mvcc.Change.del)).lookup it = some id' →
            id' ∈ L.filter (· != id) := by
        intro it id' hit
        rw [hfilt]
        refine ⟨HIL4 it id' hit, ?_⟩
        rintro rfl
        rw [mvcc.leaseItemsOf_dels] at hit
        by_cases hk : it.Key' ∈ ks'
        · rw [if_pos hk] at hit; cases hit
        · rw [if_neg hk] at hit
          apply hk
          apply Hperm.mem_iff.1
          apply (Hks.1 it.Key').2
          cases it; exact hit
      have hC5 : ∀ x : w64, x ∈ L.filter (· != id) ↔ ((C4.delete id).lookup x).isSome := by
        intro x
        rw [hfilt, HC4 x, GMap.lookup_delete_iff]
        by_cases hx : id = x
        · subst hx; simp
        · simp [hx, Ne.symm hx]
      imod hist_append _ γr hs Sm _ (C4.delete id, _, T.delete id) ⊤ (fun _ _ => CoPset.mem_full)
        Hlast (fun hT => tieSub_delete C4 _ _ T id hT)
        (fun hok hh => setsOk_delete Hlast hok hh) (fun h => by rw [Hmode] at h; cases h)
        (histOnce_delete Hlast)
        (fun x hx => by
          rcases hx with hx | ⟨it, hx⟩
          · left; dsimp only at hx ⊢
            rw [GMap.lookup_delete_iff] at hx
            split at hx
            · cases hx
            · exact hx
          · left; dsimp only at hx ⊢
            exact (HC4 x).1 (HIL4 it x hx))
        w (winStep_same w _) (fun _ => itemsLive_of _ hIL5 hC5)
        $$ [$Hrdi $Hpr $Ho $Hhl $HSo $Hwo] with ⟨Ho, Hhl, HSo, Hwo⟩
      imodintro
      have hlast' : (hs ++ [(C4.delete id, mvcc.pendItems σ₀.log (ks'.map mvcc.Change.del),
          T.delete id)]).getLast? =
          some (C4.delete id, mvcc.pendItems σ₀.log (ks'.map mvcc.Change.del), T.delete id) := by
        simp
      wp_apply sync.RWMutex.wp_Unlock_guard $$ [$Hlk Hlm HM Him HI Hrdf Ha Hg Hdc Hnp Hnot Hh Hhq Hcp
          Hmeta Hbl Hdt Htm Hhl]
      · inext
        iunfold lessorMu
        iexists lm2, im2, (C4.delete id), _, rd2, (L.filter (· != id))
        iframe Hlm HM Him HI Hrdf Ha Hg
        isplitr
        · ipureintro
          intro x
          rw [hfilt, HL2 x, GMap.lookup_delete_iff]
          by_cases hx : id = x
          · subst hx; simp
          · simp [hx, Ne.symm hx]
        isplitr
        · -- the map's receipt: the map shrinks
          iapply (preceipt_mono (GF := GF) (m := GMap.size (C4.delete id)) (n := GMap.size C4)
            (by rw [GMap.map_size_delete_Some _ _ _ hC4l]; omega))
          iexact Hsz2
        isplitr
        · icases (BigSepM.bigSepM_delete (Φ := fun _ x => isLeaseObj (GF := GF) (mvccLeases γ) x) HM2l).1 $$ Hls2
            with ⟨-, #H⟩
          iexact H
        isplitl [Hdc Hnp Hnot Hh Hhq Hcp Hmeta Hbl Hdt Htm]
        · iunfold lessorExtra
          iexists dc, np, h, hx, _
          icases Hstr with ⟨#Hsr, #Hmtt, #Htts⟩
          ihave #Htts' := lessorTtls_delete lp C4 id l4 hC4l $$ Htts
          iframe; iframe Hsr Hmtt Htts'
        iexists γr, _; iframe Hpr Hhl
        ipureintro; exact ⟨_, hlast'⟩
      (try wp_auto)
      -- the deferred `close(l.revokec)`
      wp_apply (wp_revokec_close c) $$ [$Hrcl]
      (try wp_auto)
      iapply HΦ
      iframe Hrdr Hbk
      isplitl [Hrof]
      · iunfold rdOwn; iexists lp; iframe Hpin Hrof
      isplitl [Hbeon]
      · iunfold lessorBeOn; iexact Hbeon
      iright
      isplitr
      · ipureintro; exact ⟨hidL, rfl⟩
      iframe HY Hrb
      rw [txn.stateAfter_commitLog]
      isplitl [Hfr Him4 HI4 Hcm Ho HSo Hwo]
      · iunfold leaseOwnW; iframe Hfr
        iunfold leaseClosers
        iexists lp, γga, γcl, (C4.delete id), im4
        iframe Hp Him4 HI4 Hcm
        isplitr
        · ipureintro; exact hC5
        isplitr
        · ipureintro; exact hIL5
        isplitr
        · ipureintro; exact HIS4
        iexists γr, _, Sm; iframe Hpr Ho HSo Hwo; ipureintro; exact ⟨_, hlast'⟩
      iunfold leaseRevokers
      iexists lp, γga, γcl, (C3.delete id)
      iframe Hp Hrs
      ipureintro
      intro x
      rw [hfilt, HC3 x, GMap.lookup_delete_iff]
      by_cases hx : id = x
      · subst hx; simp
      · simp [hx, Ne.symm hx]

theorem lease.lessor.Revoke.wp_proof
    (hKeys : lease.Lease.Keys.spec (GF := GF) (hG := hG))
    (hSort : sort.StringSlice.Sort.spec (GF := GF) (hG := hG))
    (hUDL : schema.UnsafeDeleteLease.spec (GF := GF) (hG := hG))
    (hBT : backend.backend.BatchTx.spec (GF := GF) (hG := hG))
    (hsh : mvcc.api.shapes.law (GF := GF) (hG := hG))
    (hisB : mvcc.api.mvccBackend_isBackend.law (GF := GF) (hG := hG))
    (hLD : mvcc.api.mvccTxn_leaseDelete.law (GF := GF) (hG := hG)) :
    lease.lessor.Revoke.spec (GF := GF) (hG := hG) := by
  apply lease.lessor.Revoke.wp_proofAt
    (fun B _ r => backend.rbPart B.γB (· = mvcc.leaseName) r)
    (fun _ P Y => iprop(|={⊤}=> P ∗ Y)) hKeys hSort hUDL hBT hsh hisB
  intro tw γ trace σ pend q bk Pk t b key k dq r Φ
  iintro ⟨-, H⟩
  iapply hLD tw γ trace σ pend q bk Pk t b key k dq (· = mvcc.leaseName) r Φ rfl $$ H

end proof

end EtcdGrove
end Perennial
