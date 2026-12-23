//go:build !grpcmodel

package newstream

import (
	"google.golang.org/grpc"
	"google.golang.org/grpc/encoding/gzip"
)

// model: whether the tests run against this repository's model of grpc (models/grpc/gomodel.py, tag grpcmodel).
const model = false

var compressors = []optCase{{grpc.UseCompressor(gzip.Name), true}, {grpc.UseCompressor("none-such"), false}}
