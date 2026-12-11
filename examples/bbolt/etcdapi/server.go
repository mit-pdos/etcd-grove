package etcdapi

import (
	"net"
	"os"
	"sync"
	"syscall"

	bolt "go.etcd.io/bbolt"
	berrors "go.etcd.io/bbolt/errors"
)

// initialMmapSize is etcd's backend.InitialMmapSize (10 GiB), the initial mmap size of its
// database at its default configuration.
const initialMmapSize = 10 * 1024 * 1024 * 1024

// defragFillPercent is the fill percent etcd's defragmentation sets on each bucket it copies into.
const defragFillPercent = 0.9

// etcdOptions are the options etcd's backend opens its database with on Linux at its default
// configuration (backend.newBackend over config_linux.go's boltOpenOptions and
// DefaultBackendConfig): MAP_POPULATE, NoFreelistSync, a 10 GiB initial mmap, the map freelist
// (embed's default), NoSync, NoGrowSync and Mlock off, no Timeout. etcd also passes its zap logger;
// here bbolt's own (nil: the discard logger).
func etcdOptions() *bolt.Options {
	return &bolt.Options{
		MmapFlags:       syscall.MAP_POPULATE,
		NoFreelistSync:  true,
		InitialMmapSize: initialMmapSize,
		FreelistType:    bolt.FreelistMapType,
	}
}

// server is the server's state: its directory and its open database.
type server struct {
	dir string
	// mu is held shared by every transaction and exclusively by a defragmentation, which replaces
	// db (etcd's backend.mu with its batchTx and readTx locks).
	mu sync.RWMutex
	db *bolt.DB
	// snapMu serializes the snapshots (they share one file).
	snapMu sync.Mutex
}

// Server is the server's machine: it opens the database d.Dir/db with etcd's options and serves the
// checker's requests at d.Server, each connection in a goroutine of its own. It never returns once
// it serves; after a crash the machine runs Server again, which reopens the database. It returns at
// once if d is not well formed, or if the database cannot be opened, its directory synced or the address
// listened at.
func Server(d Deployment) {
	if !WellFormed(d) {
		return
	}
	db, err := bolt.Open(d.Dir+"/db", 0o600, etcdOptions())
	if err != nil {
		return
	}
	// Open may have created d.Dir/db, and its fdatasync of the new file does not make the name
	// durable (fsync(2): the directory needs an fsync of its own): sync d.Dir before serving.
	if syncDir(d.Dir) != nil {
		return
	}
	s := &server{dir: d.Dir, db: db}
	l, err := net.Listen("tcp", d.Server)
	if err != nil {
		return
	}
	for {
		c, err := l.Accept()
		if err == nil {
			go s.serve(c)
		}
	}
}

// rollback rolls the open transaction tx back. Rollback cannot fail on an open transaction: etcd's
// backend treats a failure as fatal (lg.Fatal("failed to rollback tx")), and so does the server.
func rollback(tx *bolt.Tx) {
	if err := tx.Rollback(); err != nil {
		panic("etcdapi: Rollback of an open transaction failed")
	}
}

// end ends the open transaction tx, by Commit if commit (codeErr if it fails: bbolt has then rolled
// tx back), else by Rollback.
func end(tx *bolt.Tx, commit bool) byte {
	if !commit {
		rollback(tx)
		return codeOK
	}
	if tx.Commit() != nil {
		return codeErr
	}
	return codeOK
}

// forEach is the entries of b, by ForEach (etcd's unsafeForEach).
func forEach(b *bolt.Bucket) []Pair {
	var ps []Pair
	b.ForEach(func(k, v []byte) error {
		ps = append(ps, Pair{Key: string(k), Val: string(v)})
		return nil
	})
	return ps
}

// unsafeRange is etcd's unsafeRange (batch_tx.go) over the cursor c of a bucket: from Seek(op.Key),
// by Next, the entries below op.End, at most op.Limit of them (if not 0); with no End, the entry of
// op.Key alone.
func unsafeRange(c *bolt.Cursor, op Op) []Pair {
	limit := op.Limit
	if op.End == "" {
		limit = 1
	}
	var ps []Pair
	for k, v := c.Seek([]byte(op.Key)); k != nil; k, v = c.Next() {
		if op.End == "" && string(k) != op.Key || op.End != "" && string(k) >= op.End {
			break
		}
		ps = append(ps, Pair{Key: string(k), Val: string(v)})
		if uint64(len(ps)) == limit {
			break
		}
	}
	return ps
}

// upToKey is what etcd's hashBucketUpToKey reads over the cursor c of a bucket: from First, by
// Next, the entries up to the key last, included.
func upToKey(c *bolt.Cursor, last string) []Pair {
	var ps []Pair
	for k, v := c.First(); k != nil; k, v = c.Next() {
		ps = append(ps, Pair{Key: string(k), Val: string(v)})
		if string(k) == last {
			break
		}
	}
	return ps
}

// hashRead is the whole database of tx as etcd's backend.Hash reads it: the root's cursor
// (tx.Cursor) visits the top-level buckets' names by First and Next, and each bucket (tx.Bucket)
// is read by ForEach. Every name at the root is a bucket's.
func hashRead(tx *bolt.Tx) []Bkt {
	var bs []Bkt
	c := tx.Cursor()
	for next, _ := c.First(); next != nil; next, _ = c.Next() {
		b := tx.Bucket(next)
		if b == nil {
			panic("etcdapi: a name at the root is not a bucket's")
		}
		bs = append(bs, Bkt{Name: string(next), Pairs: forEach(b)})
	}
	return bs
}

// fileWriter writes to f, and has no other method: etcd streams a snapshot through an io.Pipe,
// whose writer has none, so tx.WriteTo copies by Write alone.
type fileWriter struct{ f *os.File }

func (w fileWriter) Write(b []byte) (int, error) { return w.f.Write(b) }

// snapshot is opSnapshot's result in the read-only transaction tx: the database as a snapshot of tx
// holds it, read back. As etcd's snapshots (Maintenance.Snapshot, a member's snapshot), tx.WriteTo
// writes the transaction's database to a writer, here into the file d.Dir/snap (where etcd's
// receiver keeps it), which bolt.Open then opens with etcd's options (as etcd opens a received
// snapshot as its backend) and reads as hashRead. An error of the environment gives codeErr.
func (s *server) snapshot(tx *bolt.Tx) Result {
	s.snapMu.Lock()
	defer s.snapMu.Unlock()
	path := s.dir + "/snap"
	os.Remove(path)
	f, err := os.OpenFile(path, os.O_RDWR|os.O_CREATE|os.O_EXCL, 0o600)
	if err != nil {
		return Result{Code: codeErr}
	}
	_, werr := tx.WriteTo(fileWriter{f: f})
	cerr := f.Close()
	if werr != nil || cerr != nil {
		os.Remove(path)
		return Result{Code: codeErr}
	}
	sdb, err := bolt.Open(path, 0o600, etcdOptions())
	if err != nil {
		os.Remove(path)
		return Result{Code: codeErr}
	}
	var bs []Bkt
	err = sdb.View(func(stx *bolt.Tx) error {
		bs = hashRead(stx)
		return nil
	})
	sdb.Close()
	os.Remove(path)
	if err != nil {
		return Result{Code: codeErr}
	}
	return Result{Dump: bs}
}

// runOp runs op in the open transaction tx (writable or not) and returns its result. A write in a
// read-only transaction, or a snapshot in a writable one, is not run (codeBad; the checker sends
// neither). The checker's names and keys are never empty and its values are within bbolt's limits;
// as etcd's backend, the server treats a failure of a write as fatal.
func (s *server) runOp(tx *bolt.Tx, writable bool, op Op) Result {
	if writes(op.Kind) && !writable || op.Kind == opSnapshot && writable {
		return Result{Code: codeBad}
	}
	switch op.Kind {
	case opHash:
		return Result{Dump: hashRead(tx)}
	case opSnapshot:
		return s.snapshot(tx)
	case opCreateBucket:
		// etcd's UnsafeCreateBucket: a failure is fatal
		if _, err := tx.CreateBucketIfNotExists([]byte(op.Bucket)); err != nil {
			panic("etcdapi: CreateBucketIfNotExists failed")
		}
		return Result{}
	case opDeleteBucket:
		// etcd's UnsafeDeleteBucket: a failure other than ErrBucketNotFound is fatal
		err := tx.DeleteBucket([]byte(op.Bucket))
		if err == berrors.ErrBucketNotFound {
			return Result{}
		}
		if err != nil {
			panic("etcdapi: DeleteBucket failed")
		}
		return Result{Found: true}
	}
	b := tx.Bucket([]byte(op.Bucket))
	if b == nil {
		return Result{Code: codeNoBucket}
	}
	switch op.Kind {
	case opGet:
		v := b.Get([]byte(op.Key))
		return Result{Found: v != nil, Val: string(v)}
	case opRange:
		return Result{Pairs: unsafeRange(b.Cursor(), op)}
	case opUpTo:
		return Result{Pairs: upToKey(b.Cursor(), op.Key)}
	case opForEach:
		return Result{Pairs: forEach(b)}
	case opPut:
		// etcd's unsafePut: a failure is fatal
		if err := b.Put([]byte(op.Key), []byte(op.Val)); err != nil {
			panic("etcdapi: Put failed")
		}
		return Result{}
	case opDelete:
		// etcd's UnsafeDelete: a failure is fatal
		if err := b.Delete([]byte(op.Key)); err != nil {
			panic("etcdapi: Delete failed")
		}
		return Result{}
	}
	return Result{Code: codeBad}
}

// oneShot runs ops in a transaction of its own, as etcd's batchTx (Begin(true), the operations,
// Commit) and readTx (Begin(false), the operations, Rollback) do; a writable one ends by Rollback
// unless commit. The code is codeErr if Begin or Commit fails.
func (s *server) oneShot(writable, commit bool, ops []Op) (byte, []Result) {
	tx, err := s.db.Begin(writable)
	if err != nil {
		return codeErr, nil
	}
	var rs []Result
	for _, op := range ops {
		rs = append(rs, s.runOp(tx, writable, op))
	}
	return end(tx, writable && commit), rs
}

// view runs ops in a db.View (etcd's Hash and hashBucketUpToKey). The code is codeErr if View fails.
func (s *server) view(ops []Op) (byte, []Result) {
	var rs []Result
	err := s.db.View(func(tx *bolt.Tx) error {
		for _, op := range ops {
			rs = append(rs, s.runOp(tx, false, op))
		}
		return nil
	})
	if err != nil {
		return codeErr, nil
	}
	return codeOK, rs
}

// shared runs ops in one read-only transaction that concurrent goroutines share, one per operation,
// as etcd's readTx is shared by its concurrent readers (baseReadTx.UnsafeRange, UnsafeForEach,
// concurrentReadTx); once they are all done, it is rolled back. The code is codeErr if Begin fails.
func (s *server) shared(ops []Op) (byte, []Result) {
	tx, err := s.db.Begin(false)
	if err != nil {
		return codeErr, nil
	}
	rs := make([]Result, len(ops))
	var wg sync.WaitGroup
	for i := range ops {
		j := i
		wg.Add(1)
		go func() {
			rs[j] = s.runOp(tx, false, ops[j])
			wg.Done()
		}()
	}
	wg.Wait()
	rollback(tx)
	return codeOK, rs
}

// defragdb copies every bucket of odb into tmpdb, as etcd's defragdb does: in a read-only
// transaction of odb, the root's cursor (tx.Cursor) visits the buckets by First and Next; each is
// read by ForEach into the bucket of the same name of a writable transaction of tmpdb
// (CreateBucketIfNotExists, FillPercent 0.9), which is committed and begun again (Bucket,
// FillPercent 0.9) once more than limit entries went into it (etcd's defragLimit); then the last
// commit. Unlike etcd's, it does not roll back a transaction of tmpdb that a failed Commit closed
// or a failed Begin did not open (nonissues/etcd-backend-defrag-rollback-nil-tx.md). The keys and
// values copied are within bbolt's limits (bbolt stored them), so a failure of Put is fatal, as in
// etcd's backend.
func defragdb(odb, tmpdb *bolt.DB, limit uint64) error {
	tmptx, err := tmpdb.Begin(true)
	if err != nil {
		return err
	}
	tx, err := odb.Begin(false)
	if err != nil {
		rollback(tmptx)
		return err
	}
	defer rollback(tx)
	c := tx.Cursor()
	count := uint64(0)
	for next, _ := c.First(); next != nil; next, _ = c.Next() {
		b := tx.Bucket(next)
		if b == nil {
			panic("etcdapi: a name at the root is not a bucket's")
		}
		tmpb, err := tmptx.CreateBucketIfNotExists(next)
		if err != nil {
			panic("etcdapi: defrag: CreateBucketIfNotExists failed")
		}
		tmpb.FillPercent = defragFillPercent
		err = b.ForEach(func(k, v []byte) error {
			count++
			if count > limit {
				if err := tmptx.Commit(); err != nil {
					return err
				}
				ntx, err := tmpdb.Begin(true)
				if err != nil {
					return err
				}
				tmptx = ntx
				tmpb = tmptx.Bucket(next)
				tmpb.FillPercent = defragFillPercent
				count = 0
			}
			if err := tmpb.Put(k, v); err != nil {
				panic("etcdapi: defrag: Put failed")
			}
			return nil
		})
		if err != nil {
			return err
		}
	}
	return tmptx.Commit()
}

// syncDir syncs the directory dir (etcd's syncParentDir: fileutil.OpenDir, then Fsync).
func syncDir(dir string) error {
	df, err := os.Open(dir)
	if err != nil {
		return err
	}
	if err := df.Sync(); err != nil {
		df.Close()
		return err
	}
	return df.Close()
}

// defrag defragments the database as etcd's blocking defragmentation does (backend.defrag), with
// every transaction held off (s.mu): it opens the temporary database d.Dir/db.tmp with etcd's
// options but NoSync (createDefragTmpDB, which creates a fresh file), copies the database into it
// (defragdb), and then (finishDefrag) closes the database, syncs and closes the temporary one,
// renames it over d.Dir/db, syncs the directory, and opens the database again with etcd's options.
// A failure before the database is closed leaves it as it was (codeErr); after, as in etcd's
// backend, a failure is fatal.
func (s *server) defrag(limit uint64) byte {
	s.mu.Lock()
	defer s.mu.Unlock()
	tmpPath := s.dir + "/db.tmp"
	dbPath := s.dir + "/db"
	os.Remove(tmpPath)
	opts := etcdOptions()
	opts.NoSync = true
	tmpdb, err := bolt.Open(tmpPath, 0o600, opts)
	if err != nil {
		os.Remove(tmpPath)
		return codeErr
	}
	if err := defragdb(s.db, tmpdb, limit); err != nil {
		tmpdb.Close()
		os.Remove(tmpPath)
		return codeErr
	}
	if err := s.db.Close(); err != nil {
		panic("etcdapi: defrag: failed to close the database")
	}
	if err := tmpdb.Sync(); err != nil {
		panic("etcdapi: defrag: failed to sync the temporary database")
	}
	if err := tmpdb.Close(); err != nil {
		panic("etcdapi: defrag: failed to close the temporary database")
	}
	if err := os.Rename(tmpPath, dbPath); err != nil {
		panic("etcdapi: defrag: failed to rename the temporary database")
	}
	if err := syncDir(s.dir); err != nil {
		panic("etcdapi: defrag: failed to sync the directory")
	}
	db, err := bolt.Open(dbPath, 0o600, etcdOptions())
	if err != nil {
		panic("etcdapi: defrag: failed to open the database")
	}
	s.db = db
	return codeOK
}

// answer sends a transaction's answer: its code and its operations' results.
func answer(c net.Conn, code byte, rs []Result) {
	var e enc
	e.byte1(code)
	e.u64(uint64(len(rs)))
	for _, r := range rs {
		e.result(r)
	}
	send(c, e.b)
}

// ops decodes a request's operations.
func (d *dec) ops() []Op {
	var ops []Op
	n := d.u64()
	for i := uint64(0); i < n && d.ok; i++ {
		ops = append(ops, d.op())
	}
	return ops
}

// serve serves connection c: one transaction of one round trip, one session, or one
// defragmentation. A transaction stays on this goroutine (but a shared one's operations), and a
// session's is rolled back as soon as its connection fails or idles for ioTimeout, so a client that
// disappears holds the writer's lock or a reader's for that long at most.
func (s *server) serve(c net.Conn) {
	defer c.Close()
	d, ok := recv(c)
	if !ok {
		return
	}
	kind := d.byte1()
	if kind == reqDefrag {
		limit := d.u64()
		if !d.ok {
			return
		}
		var e enc
		e.byte1(s.defrag(limit))
		send(c, e.b)
		return
	}
	s.mu.RLock()
	defer s.mu.RUnlock()
	switch kind {
	case reqTxn:
		writable := d.bool1()
		commit := d.bool1()
		ops := d.ops()
		if !d.ok {
			return
		}
		code, rs := s.oneShot(writable, commit, ops)
		answer(c, code, rs)
	case reqView:
		ops := d.ops()
		if !d.ok {
			return
		}
		code, rs := s.view(ops)
		answer(c, code, rs)
	case reqShared:
		ops := d.ops()
		if !d.ok {
			return
		}
		code, rs := s.shared(ops)
		answer(c, code, rs)
	case reqBegin:
		writable := d.bool1()
		if !d.ok {
			return
		}
		tx, err := s.db.Begin(writable)
		var e enc
		if err != nil {
			e.byte1(codeErr)
			send(c, e.b)
			return
		}
		e.byte1(codeOK)
		if send(c, e.b) {
			s.serveSession(tx, writable, c)
		} else {
			rollback(tx)
		}
	}
}

// serveSession serves a session's requests on c with its open transaction tx until its end: each
// operation is run and answered; the end commits (a writable transaction, if asked) or rolls back tx
// and is answered with its code. On any other request, or a failed or idle connection, tx is rolled
// back.
func (s *server) serveSession(tx *bolt.Tx, writable bool, c net.Conn) {
	for {
		d, ok := recv(c)
		if !ok {
			rollback(tx)
			return
		}
		kind := d.byte1()
		if kind == reqOp {
			op := d.op()
			if !d.ok {
				rollback(tx)
				return
			}
			var e enc
			e.result(s.runOp(tx, writable, op))
			send(c, e.b)
			continue
		}
		commit := d.bool1()
		if kind != reqEnd || !d.ok {
			rollback(tx)
			return
		}
		var e enc
		e.byte1(end(tx, writable && commit))
		send(c, e.b)
		return
	}
}
