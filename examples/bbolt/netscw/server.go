package netscw

import (
	"net"
	"os"

	bolt "go.etcd.io/bbolt"
	berrors "go.etcd.io/bbolt/errors"
)

// Server is the server's machine: it opens the database d.Dir/db (bbolt's default options:
// fsync at every commit) and serves the checker's transactions at d.Server, each connection in a
// goroutine of its own. It never returns once it serves; after a crash the machine runs Server
// again, which reopens the database. It returns at once if d is not well formed, or if the
// database cannot be opened, its directory synced or the address listened at.
func Server(d Deployment) {
	if !WellFormed(d) {
		return
	}
	db, err := bolt.Open(d.Dir+"/db", 0o600, nil)
	if err != nil {
		return
	}
	// Open may have created d.Dir/db, and its fdatasync of the new file does not make the name
	// durable (fsync(2): the directory needs an fsync of its own): sync d.Dir before serving.
	if syncDir(d.Dir) != nil {
		return
	}
	l, err := net.Listen("tcp", d.Server)
	if err != nil {
		return
	}
	for {
		c, err := l.Accept()
		if err == nil {
			go serve(db, c)
		}
	}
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

// code is err's result code.
func code(err error) byte {
	switch err {
	case nil:
		return codeOK
	case berrors.ErrTxNotWritable:
		return codeTxNotWritable
	case berrors.ErrKeyRequired:
		return codeKeyRequired
	case berrors.ErrIncompatibleValue:
		return codeIncompatibleValue
	case berrors.ErrBucketExists:
		return codeBucketExists
	case berrors.ErrBucketNotFound:
		return codeBucketNotFound
	case berrors.ErrBucketNameRequired:
		return codeBucketNameRequired
	}
	return codeOther
}

// bucketAt is the bucket of tx at path (non-empty), or nil if there is none.
func bucketAt(tx *bolt.Tx, path []string) *bolt.Bucket {
	b := tx.Bucket([]byte(path[0]))
	for i := 1; i < len(path) && b != nil; i++ {
		b = b.Bucket([]byte(path[i]))
	}
	return b
}

// scanCursor runs op's scan with the cursor c (of the bucket or of the root).
func scanCursor(c *bolt.Cursor, op Op) []Pair {
	var ps []Pair
	visit := func(k, v []byte) {
		ps = append(ps, Pair{Key: string(k), Bucket: v == nil, Val: string(v)})
	}
	if !op.Reverse {
		for k, v := c.Seek([]byte(op.Key)); k != nil && (!op.HasHi || string(k) < op.Hi); k, v = c.Next() {
			visit(k, v)
		}
		return ps
	}
	var k, v []byte
	if op.HasHi {
		k, v = c.Seek([]byte(op.Hi))
		if k == nil {
			k, v = c.Last()
		} else {
			k, v = c.Prev()
		}
	} else {
		k, v = c.Last()
	}
	for ; k != nil && string(k) >= op.Key; k, v = c.Prev() {
		visit(k, v)
	}
	return ps
}

// dumpBucket is the entries below b (path: b's path below the dumped bucket), by ForEach, in key
// order, each nested bucket's after its own entry.
func dumpBucket(b *bolt.Bucket, path []string) []Entry {
	var es []Entry
	b.ForEach(func(k, v []byte) error {
		es = append(es, Entry{Path: path, Item: Pair{Key: string(k), Bucket: v == nil, Val: string(v)}})
		if v == nil {
			sub := append(append([]string{}, path...), string(k))
			es = append(es, dumpBucket(b.Bucket(k), sub)...)
		}
		return nil
	})
	return es
}

// dumpRoot is the entries of tx's whole database, by tx.ForEach, as dumpBucket's.
func dumpRoot(tx *bolt.Tx) []Entry {
	var es []Entry
	tx.ForEach(func(name []byte, b *bolt.Bucket) error {
		es = append(es, Entry{Item: Pair{Key: string(name), Bucket: true}})
		es = append(es, dumpBucket(b, []string{string(name)})...)
		return nil
	})
	return es
}

// runOp runs op in tx and returns its result. Values are never empty (the checker writes none),
// so a nil value is a nested bucket's or an absent key's.
func runOp(tx *bolt.Tx, op Op) Result {
	if len(op.Path) == 0 {
		switch op.Kind {
		case opScan:
			return Result{Pairs: scanCursor(tx.Cursor(), op)}
		case opDump:
			return Result{Dump: dumpRoot(tx)}
		case opCreateBucket:
			_, err := tx.CreateBucket([]byte(op.Key))
			return Result{Code: code(err)}
		case opCreateIfMissing:
			_, err := tx.CreateBucketIfNotExists([]byte(op.Key))
			return Result{Code: code(err)}
		case opDeleteBucket:
			return Result{Code: code(tx.DeleteBucket([]byte(op.Key)))}
		}
		return Result{Code: codeNoBucket}
	}
	b := bucketAt(tx, op.Path)
	if b == nil {
		return Result{Code: codeNoBucket}
	}
	switch op.Kind {
	case opGet:
		v := b.Get([]byte(op.Key))
		return Result{Found: v != nil, Val: string(v)}
	case opPut:
		return Result{Code: code(b.Put([]byte(op.Key), []byte(op.Val)))}
	case opDelete:
		return Result{Code: code(b.Delete([]byte(op.Key)))}
	case opCondPut:
		v := b.Get([]byte(op.Key))
		if (v != nil) != op.ExpectFound || (v != nil && string(v) != op.Expect) {
			return Result{}
		}
		c := code(b.Put([]byte(op.Key), []byte(op.Val)))
		return Result{Code: c, Found: c == codeOK}
	case opScan:
		return Result{Pairs: scanCursor(b.Cursor(), op)}
	case opDump:
		return Result{Dump: dumpBucket(b, nil)}
	case opCreateBucket:
		_, err := b.CreateBucket([]byte(op.Key))
		return Result{Code: code(err)}
	case opCreateIfMissing:
		_, err := b.CreateBucketIfNotExists([]byte(op.Key))
		return Result{Code: code(err)}
	case opDeleteBucket:
		return Result{Code: code(b.DeleteBucket([]byte(op.Key)))}
	}
	return Result{Code: codeOther}
}

// runOps runs the operations of the request d in tx (a one-shot transaction's body) and returns
// their results.
func runOps(tx *bolt.Tx, d *dec) []Result {
	var rs []Result
	n := d.u64()
	for i := uint64(0); i < n && d.ok; i++ {
		op := d.op()
		if d.ok {
			rs = append(rs, runOp(tx, op))
		}
	}
	return rs
}

// answer sends a one-shot transaction's answer: its code and its operations' results.
func answer(c net.Conn, err error, rs []Result) {
	var e enc
	e.byte1(code(err))
	e.u64(uint64(len(rs)))
	for _, r := range rs {
		e.result(r)
	}
	send(c, e.b)
}

// serve serves connection c: one one-shot transaction or one session. The transaction stays on
// this goroutine (a bbolt transaction is not safe for concurrent use), and a session's is rolled
// back as soon as its connection fails or idles for ioTimeout, so a client that disappears holds
// the writer's lock or a reader's for that long at most.
func serve(db *bolt.DB, c net.Conn) {
	defer c.Close()
	d, ok := recv(c)
	if !ok {
		return
	}
	switch d.byte1() {
	case reqUpdate:
		var rs []Result
		err := db.Update(func(tx *bolt.Tx) error {
			rs = runOps(tx, &d)
			return nil
		})
		answer(c, err, rs)
	case reqView:
		var rs []Result
		err := db.View(func(tx *bolt.Tx) error {
			rs = runOps(tx, &d)
			return nil
		})
		answer(c, err, rs)
	case reqBegin:
		writable := d.bool1()
		if !d.ok {
			return
		}
		tx, err := db.Begin(writable)
		var e enc
		e.byte1(code(err))
		if err != nil {
			send(c, e.b)
			return
		}
		if send(c, e.b) {
			serveSession(tx, c)
		} else {
			tx.Rollback()
		}
	}
}

// serveSession serves a session's requests on c with its transaction tx until its end: each
// operation is run and answered; the end commits (or rolls back) tx and is answered with its
// code. A read-only transaction's Commit fails (bbolt's ErrTxNotWritable), and it is then
// rolled back. On any other request, or a failed or idle connection, tx is rolled back.
func serveSession(tx *bolt.Tx, c net.Conn) {
	for {
		d, ok := recv(c)
		if !ok {
			tx.Rollback()
			return
		}
		kind := d.byte1()
		if kind == reqOp {
			op := d.op()
			if !d.ok {
				tx.Rollback()
				return
			}
			var e enc
			e.result(runOp(tx, op))
			send(c, e.b)
			continue
		}
		commit := d.bool1()
		if kind != reqEnd || !d.ok {
			tx.Rollback()
			return
		}
		var err error
		if commit {
			err = tx.Commit()
			if err != nil {
				tx.Rollback()
			}
		} else {
			err = tx.Rollback()
		}
		var e enc
		e.byte1(code(err))
		send(c, e.b)
		return
	}
}
