/- Read the actual schema.Key bucket in a bbolt View. The callback copies
the key and value bytes while its transaction is still live. -/
module
public import GeneratedProof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.backup
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SnapshotHistoryLinked
public import Proof.go_etcd_io.etcd.server.v3.storage.schema.bucket__Name
public import Proof.go_etcd_io.bbolt.ForEachReaderLinked

@[expose] public section

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536

noncomputable section

namespace Perennial.EtcdGrove.etcd_dist
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Fs backend.SnapshotPipe
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open _root_.Perennial.go_etcd_io.etcd.server.v3.storage

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [go.Semantics]
variable [backup.Assumptions] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

/-- One read transaction on a private database. If Begin fails, the callback
has not run and the caller still owns its captured state P. -/
def historyView (db : Loc) (γ : bbolt.BoltName) (D : backend.Data)
    (start finish : IProp GF) : IProp GF :=
  iprop(∀ (fn : GoFunc) (P Q : IProp GF),
    {{ start ∗ levelTok 0 ∗ P ∗ (∀ tx : Loc, P -∗ bbolt.boltTx tx γ (1 : Qp).half (bbolt.TxView.ro D) -∗
        WP (App (Val #fn) (Val #tx)) {{ v, ⌜v = #GoInterface.nil⌝ ∗
          bbolt.boltTx tx γ (1 : Qp).half (bbolt.TxView.ro D) ∗ Q }}) }}
      (App (Val (db @!! go.GoType.PointerType go_etcd_io.bbolt.DB.ty @!! go!"View")) (Val #fn))
    {{ (err : GoInterface), RET #err; finish ∗ levelTok 0 ∗
       ((⌜err = GoInterface.nil⌝ ∗ Q) ∨ (⌜err ≠ GoInterface.nil⌝ ∗ P)) }})

/-- A handle needs only one View followed by Close, even if View fails. -/
def historyHandle (db : Loc) (D : backend.Data) : IProp GF :=
  iprop(∃ (γ : bbolt.BoltName) (start finish : IProp GF),
    start ∗ historyView db γ D start finish ∗
    {{ finish }} (App (Val (db @!! go.GoType.PointerType go_etcd_io.bbolt.DB.ty @!! go!"Close")) (Val #()))
      {{ (e : GoInterface), RET #e; True }})

/-- A database with the standard bbolt resources supplies this handle.
The callback's captured state travels in the read update. If Begin fails,
we can fire the unused update ourselves to get that state back. -/
theorem historyHandle_of_bolt [HasExt reflectExt] (db : Loc) (γ : bbolt.BoltName)
    (i : Ino) (D : backend.Data) (hl : γ.lvl = 0) :
    bbolt.isBolt (GF := GF) db γ ∗ bbolt.boltIno γ i ∗ bbolt.boltCloser γ ∗
      bbolt.boltState γ 1 D ⊢ historyHandle db D := by
  iintro ⟨#Hdb, #Hi, Hc, Hs⟩
  iunfold historyHandle
  iexists γ, iprop(bbolt.boltState γ 1 D ∗ bbolt.boltCloser γ), (bbolt.boltCloser γ)
  isplitl [Hs Hc]
  · iframe
  isplitr
  · iunfold historyView
    iintro %fn %P %Q !> %Φ ⟨⟨Hs, Hc⟩, Htok, HP, Hfn⟩ HΦ
    let A := fun x : backend.Data × Nat => iprop(⌜x.1 = D⌝ ∗ P)
    icases (bbolt.boltState_eq_V γ 1 D).1 $$ Hs with ⟨%ν, Hs⟩
    ihave Hau : bbolt.ncAUd false (fun P' => iprop(AU <{ ∃∃ (q : Qp) (D' : backend.Data) (n : Nat),
        bbolt.boltStateV γ q D' n }> @ ⊤ \ ↑γ.ns, ∅
        <{ bbolt.boltStateV γ q D' n, COMM P' (D', n) }>)) A $$ [Hs HP]
    · simp only [bbolt.ncAUd]
      iauintro
      unfold atomic_acc
      iapply fupd_mask_intro Std.LawfulSet.empty_subset
      iintro Hcl
      isimp only [texist_cons, texist_nil, tforall_nil, Std.Tele.app, ULift.down]
      iexists 1, D, ν
      iframe Hs
      isplit
      · iintro Hs
        imod Hcl
        imodintro
        iframe
      · iintro -
        imod Hcl
        imodintro
        unfold A
        iframe HP
        ipureintro; rfl
    ihave Htok : levelTok γ.lvl $$ [Htok]
    · rw [hl]; iexact Htok
    iapply wp_fupd
    wp_apply (bbolt.DB.wp_View false db γ fn A (fun e => iprop(⌜e = GoInterface.nil⌝ ∗ Q)))
      $$ [$Hdb $Htok $Hau Hfn] as %e ⟨Htok, Hres⟩
    · iintro %tx %D' %n - Htx ⟨%hD, HP⟩ -
      change D' = D at hD
      subst D'
      iapply wp_wand $$ (Hfn $$ %tx HP Htx)
      iintro %v ⟨%hv, Htx, HQ⟩
      iexists GoInterface.nil
      iframe %hv Htx HQ
      ipureintro; rfl
    isimp only [hl] at Htok
    icases Hres with (⟨%he, HQ⟩ | ⟨%he, -, Hu⟩)
    · imodintro
      iapply HΦ
      iframe Hc Htok
      ileft; iframe %he HQ
    isimp only [bbolt.ncAUd] at Hu
    ihave Hu := atomic_update_mask_weaken (Eo2 := ⊤) (fun _ _ => CoPset.mem_full) $$ Hu
    ihave Hacc := aupd_aacc $$ Hu
    unfold atomic_acc
    imod Hacc with Hacc
    isimp only [texist_cons, texist_nil, Std.Tele.app, ULift.down] at Hacc
    icases Hacc with ⟨%q, %D', %n, Hx, ⟨-, Hcommit⟩⟩
    isimp only [tforall_nil, Std.Tele.app, ULift.down] at Hcommit
    imod Hcommit $$ Hx with ⟨-, HP⟩
    imodintro
    iapply HΦ
    iframe Hc Htok
    iright; iframe %he HP
  · iintro !> %Φ Hc HΦ
    wp_apply bbolt.DB.wp_Close .tok db γ i D $$ [$Hdb $Hi Hc] as %e -
    · simp only [bbolt.closeTok, bbolt.closeHold]
      iframe
    iapply HΦ
    itrivial

/-- Open a private copy with mode 0600 and NoFreelistSync. On success
Q returns the caller’s resources needed after reading the history. -/
def historyOpen (path : GoString) (D : backend.Data) (Q : IProp GF) : IProp GF :=
  iprop(∃ access : IProp GF, access ∗ ∀ opts : Loc,
    {{ access ∗ opts ↦ ({ (zero_val go_etcd_io.bbolt.Options) with NoFreelistSync' := true } : go_etcd_io.bbolt.Options) }}
      (App (App (App (Val (@! go_etcd_io.bbolt.Open)) (Val #path)) (Val #(W32 384))) (Val #opts))
    {{ (db : Loc) (err : GoInterface), RET (PairV #db #err); ⌜err ≠ GoInterface.nil⌝ ∨
        (⌜err = GoInterface.nil⌝ ∗ historyHandle db D ∗ Q) }})

def historyRow (e : backend.Ent) : backup.record := ⟨e.1, e.2⟩

private def collected (result : Loc) (rows : List backend.Ent) : IProp GF :=
  iprop(∃ sl : GoSlice, result ↦ (backup.bucket.mk true sl) ∗
    sl ↦* (rows.map historyRow) ∗ ownSliceCap backup.record sl (DFrac.own 1))

private def readResult (result : Loc) (D : backend.Data) : IProp GF :=
  iprop(∃ sl : GoSlice, result ↦ (backup.bucket.mk (Restore.history D).isSome sl) ∗
    sl ↦* (((Restore.history D).getD []).map historyRow))

/-- A missing Key bucket and an empty one have different presence flags.
The reader cursor supplies non-nil slices even for empty values, so
only nested buckets could trigger the visitor's panic. -/
theorem wp_history (path : GoString) (D : backend.Data) (Q : IProp GF) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
        levelTok 0 ∗ historyOpen path D Q }}
      (App (Val (@! backup.history)) (Val #path))
    {{ (res : backup.bucket) (ok : Bool), RET (PairV #res #ok); levelTok 0 ∗
      (⌜ok = false⌝ ∨ (⌜ok = true ∧ res.present' = (Restore.history D).isSome⌝ ∗
        res.rows' ↦* (((Restore.history D).getD []).map historyRow) ∗ Q)) }} := by
  iintro %Φ ⟨#Hpkg, Hlev, Hopen⟩ HΦ
  wp_func_call
  wp_auto
  wp_apply wp_with_defer as %defer defer
  iunfold historyOpen at Hopen
  icases Hopen with ⟨%access, Haccess, Hopen⟩
  wp_apply Hopen $$ %_ [$Haccess «$a2»] as %db %err Hres
  · iExactEq «$a2»; rfl
  icases Hres with (%hne | ⟨%he, Hhandle, HQ⟩)
  · cases err with
    | nil => exact absurd rfl hne
    | ok e => ?_
    wp_auto
    iapply HΦ
    iframe Hlev
    ileft; ipureintro; rfl
  subst he
  iunfold historyHandle at Hhandle
  icases Hhandle with ⟨%γ, %start, %finish, Hstart, Hview, Hclose⟩
  wp_auto
  iunfold historyView at Hview
  wp_apply Hview $$ %_ %(result_ptr ↦ (zero_val backup.bucket) : IProp GF)
    %(readResult result_ptr D) [$Hstart result Hlev] as %err' ⟨Hfinish, Hlev, Hr⟩
  · iframe result Hlev
    iintro %tx Hres Ht
    ihave Hsi : (schema.schemaInit : IProp GF) $$ []
    · iapply isPkgInit_access $$ Hpkg
    icases Hsi with ⟨-, -, -, ⟨%bk, #Hk, #Hbi⟩, -⟩
    iunfold schema.bucketIs at Hbi
    icases Hbi with ⟨%name, %hbk, #Hname⟩
    subst hbk
    wp_auto
    wp_apply schema.bucket.Name.wp_proof _ $$ [$Hpkg]
    try wp_auto
    let V := bbolt.TxView.ro D
    let q := (1 : Qp).half
    wp_apply bbolt.Tx.wp_Bucket tx γ q V name schema.keyName DFrac.discard false
      $$ [Ht] as %b ⟨Ht, -, Hbucket⟩
    · simp only [Bool.false_eq_true, ite_false]
      iframe Ht Hname
      ipureintro; simp [V, bbolt.TxView.ro]
    icases Hbucket with (%hn | ⟨%hp, #Hb⟩)
    · obtain ⟨hmiss, rfl⟩ := hn
      wp_auto
      iframe Ht
      isplitr
      · ipureintro; rfl
      have hh : Restore.history D = none := by
        unfold Restore.history
        change D.lookup schema.keyName = none at hmiss
        rw [hmiss]; rfl
      iunfold readResult
      rw [hh]
      iexists slice.nil
      isplitl [Hres]
      · iExactEq Hres; rfl
      simp only [Option.getD_none, List.map_nil]
      iapply ownSlice_nil
    obtain ⟨hm, hnn⟩ := hp
    obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.mp hm
    let rows := bbolt.bktEnts m
    have hh : Restore.history D = some rows := by
      unfold Restore.history
      change D.lookup schema.keyName = some m at hm
      rw [hm]; rfl
    simp only [decide_eq_false hnn]
    wp_auto
    -- Each successful callback extends the collected prefix by exactly one row.
    wp_apply (bbolt.Bucket.wp_ForEachReader tx γ q V b schema.keyName m _
      (fun i => collected result_ptr (rows.take i)) (fun _ _ => iprop(False)) rfl)
      $$ [Ht Hres] as %err ⟨Ht, Hr⟩
    · iframe Ht Hb %hm
      isplitl [Hres]
      · iunfold collected
        iexists slice.nil
        isplitl [Hres]
        · iExactEq Hres; rfl
        isplitr
        · simp only [List.take_zero, List.map_nil]
          iapply ownSlice_nil
        iapply ownSliceCap_nil
      iintro !> %i %k %v !> %Ψ ⟨%hi, %hv, Hacc, #Hc, Ht⟩ HΨ
      obtain ⟨e, he⟩ : ∃ e, (bbolt.bktEnts m)[i]? = some e := ⟨_, List.getElem?_eq_getElem hi⟩
      unfold bbolt.curAt
      rw [he]
      icases Hc with ⟨-, #Hkey, #Hval⟩
      iunfold collected at Hacc
      icases Hacc with ⟨%sl, Hresult, Hsl, Hcap⟩
      wp_auto
      simp only [decide_eq_false hv]
      wp_auto
      ihave ⟨%dqk, Hkey', Hback⟩ := bbolt.txBytes_acc tx γ q V k e.1 $$ [$Hkey $Ht]
      wp_apply wp_bytes_to_string $$ [$Hkey'] as Hkey'
      ihave Ht := Hback $$ Hkey'
      ihave ⟨%dqv, Hval', Hback⟩ := bbolt.txBytes_acc tx γ q V v e.2 $$ [$Hval $Ht]
      wp_apply wp_bytes_to_string $$ [$Hval'] as Hval'
      ihave Ht := Hback $$ Hval'
      try wp_auto
      wp_apply wp_slice_literal (V := backup.record) [historyRow e]
      isplitr
      · ipureintro; rfl
      iintro %one ⟨Hone, -⟩
      wp_apply wp_slice_append $$ [$Hsl $Hcap $Hone] as %sl' ⟨Hsl, Hcap, -⟩
      try wp_auto
      iapply HΨ
      iframe Ht
      ileft
      isplitr
      · ipureintro; rfl
      iunfold collected
      rw [List.take_add_one, show rows[i]? = some e from he, Option.toList_some,
        List.map_append, List.map_cons, List.map_nil]
      iexists sl'
      iframe Hsl Hcap
      iExactEq Hresult; rfl
    icases Hr with (⟨%he, Hacc⟩ | ⟨%i, -, %hf⟩)
    · subst he
      try wp_auto
      iframe Ht
      isplitr
      · ipureintro; rfl
      iunfold readResult
      rw [hh]
      iunfold collected at Hacc
      icases Hacc with ⟨%sl, Hresult, Hsl, -⟩
      iexists sl
      isplitl [Hresult]
      · iExactEq Hresult; rfl
      isimp only [rows, List.take_length] at Hsl
      iExactEq Hsl; rfl
    · exact hf.elim
  icases Hr with (⟨%he, Hread⟩ | ⟨%hne, Hresult⟩)
  · subst he
    iunfold readResult at Hread
    icases Hread with ⟨%sl, Hresult, Hsl⟩
    wp_auto
    wp_apply Hclose $$ [$Hfinish] as %ce -
    try wp_auto
    iapply HΦ
    iframe Hlev
    iright
    iframe Hsl HQ
    ipureintro; exact ⟨rfl, rfl⟩
  · cases err' with
    | nil => exact absurd rfl hne
    | ok e => ?_
    wp_auto
    wp_apply Hclose $$ [$Hfinish] as %ce -
    try wp_auto
    iapply HΦ
    iframe Hlev
    ileft; ipureintro; rfl

end Perennial.EtcdGrove.etcd_dist
end
