% Prime numbers up to n: the numbers from 2 that have no divisor other than 1 and themselves.
% The constant n is the limit; there is no other input.
#const n = 100.
number(2..n).
composite(N) :- number(N), number(D), D < N, N \ D = 0.
prime(N) :- number(N), not composite(N).
#show prime/1.
