% Perfect numbers up to n: numbers that equal the sum of their proper divisors.
% The constant n is the limit; there is no other input.
#const n = 500.
number(1..n).
divisor_sum(N,S) :- number(N), S = #sum { D : number(D), D < N, N \ D = 0 }.
perfect(N) :- divisor_sum(N,N).
#show perfect/1.
