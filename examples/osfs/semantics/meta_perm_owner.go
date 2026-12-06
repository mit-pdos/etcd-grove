package semantics

import "os"

// The owner's permissions of what the program creates (etcd-grove#88, coordinator-E
// 7460073313 option (a) and 7460198442 option (i); measured on configuration C, 2026-12-06,
// meta_perm_owner_test.go, as a non-root user: nobody, uid 65534).
//
// Decision. Configuration C's permissions clause (env_config.go, "permissions";
// GooseLang/Ext/Fs/Assumptions.lean's NoIoErr) says the process may read and write every file
// and search and write every directory of the roots' trees. A non-root program can falsify it
// by its own action: a file it creates with a perm lacking owner read or write, or a directory it
// makes with a mode lacking owner read, write or search, denies its own later opens and walks
// (EACCES), and every theorem over such a run would be vacuous. The trusted models make such a
// call stuck, so that no theorem can be proved about a program that makes one:
//
//   - os.OpenFile with O_CREATE whose perm&0o600 != 0o600 (models/os/model.go's
//     modelCreatePerm; Lean: os.modelCreatePerm, premise os.CreatePermOk of the OpenFile lemmas,
//     perm &&& W32 0o600 = W32 0o600 of the create specs), whether or not the name exists;
//   - syscall.Mkdir (os.Mkdir, os.MkdirAll) below a root whose mode&0o700 != 0o700
//     (models/syscall/model.go's Mkdir; premise perm &&& W32 0o700 = W32 0o700 of the os.Mkdir,
//     os.MkdirAll specs).
//
// chmod is not translated (os.Chmod, (*File).Chmod, syscall.Chmod, Fchmod are names only), so no
// verified program can change a mode afterwards. The kernel applies the process umask to the
// mode (TestPermOwnerUmask): a umask with owner bits denies the owner what a mode the models allow
// grants, so the clause also needs the process umask to have none (umask&0o700 == 0).
//
// Outcomes, measured (meta_perm_owner_test.go, TestPermOwnerFile, TestPermOwnerDir,
// TestPermOwnerUmask, TestPermOwnerRoot):
//   - nobody creates a file (O_RDWR|O_CREAT|O_EXCL) with perm 0, 0o400 or 0o200, umask 0o022:
//     the create succeeds and its fd writes (the creating open is not checked against the new
//     mode), but reopening it O_RDWR gives EACCES. With 0o600, 0o644, 0o666 the reopen succeeds.
//   - nobody makes a directory with mode 0o600 (no search): a file cannot be created in it nor a
//     name below it looked up (EACCES); 0o500 (no write): no file can be created (EACCES); 0o300
//     (no read): it cannot be opened for listing (EACCES). With 0o700 all three succeed.
//   - umask: nobody creates a file with perm 0o600 under umask 0o200: its mode is 0o400, the fd
//     writes, the reopen O_RDWR gives EACCES; a directory 0o700 under umask 0o200 refuses a create
//     in it (EACCES). Under 0o022, 0o002 and 0o077 both succeed.
//   - root (the control: why the earlier measurements, all as root, did not see this): a file
//     created with perm 0 is reopened O_RDWR (CAP_DAC_OVERRIDE).
//
// Evidence: measured (Linux 7.0, ext4, configuration C: run-models-on-c.sh -run TestPermOwner,
// go1.27.3, 2026-12-06; all four tests pass, the helper as uid/gid 65534).
func permOwnerExample(dir string) {
	f, _ := os.OpenFile(dir+"/f", os.O_RDWR|os.O_CREATE, 0o400) // the model: stuck
	f.Close()
	os.Mkdir(dir+"/d", 0o600) // the model: stuck
}
