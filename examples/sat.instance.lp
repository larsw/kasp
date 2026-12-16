% (x1 | x2 | ~x3) & (~x1 | x3) & (~x2 | x4) & (x3 | ~x4 | x5) & (~x5 | ~x1) & (x2 | x5)
var(1..5). clause(1..6).
pos(1,1). pos(1,2). neg(1,3).
neg(2,1). pos(2,3).
neg(3,2). pos(3,4).
pos(4,3). neg(4,4). pos(4,5).
neg(5,5). neg(5,1).
pos(6,2). pos(6,5).
